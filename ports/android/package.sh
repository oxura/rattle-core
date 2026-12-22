#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Package trusted local builds. Never fetch or rebuild missing inputs.
set -euo pipefail
[[ $# == 0 || ( $# == 1 && $1 == --windows ) ]] || { echo "usage: $0 [--windows]" >&2; exit 2; }
cd "$(dirname "$0")/../.."
source lsp/tools/inputs.sh
export LC_ALL=C
unset TAR_OPTIONS GZIP
umask 022
read -r version < ports/android/VERSION
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+(-rc\.[0-9]+)?$ ]]
name=rattle-android-sdk-$version-linux-x86_64
dest=build/android/package
mkdir -p "$dest"
stage=$(mktemp -d "$dest/.package.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
pkg=$stage/$name

# Keep checkout-relative paths, not checkout permissions or extra files.
include() {
    local mode=$1 file
    shift
    for file; do
        [[ -f $file && -s $file && ! -L $file ]] || {
            echo "Expected a regular, nonempty file: $file" >&2
            exit 1
        }
        install -Dm"$mode" "$file" "$pkg/$file"
    done
}

pack() {
    tar --format=gnu --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner \
        --mode='u+rwX,go+rX,go-w' -C "$1" -cf - "${@:2}"
}

# The only recursive input is the pinned notice bundle. A default checkout
# has it in the already downloaded SDK; a local bootstrap generates it.
sdk=lsp/.toolchain/rattle
include 644 "$sdk"/lib/{core,os,access,heap,global,alloc,std}.{rti,rtc,rtb}
if [[ -d language/rattle/build/notices ]]; then
    cp -R language/rattle/build/notices/. "$pkg/notices"
else
    verify "$sdk_sha" lsp/.toolchain/sdk.tar.gz
    tar --no-same-owner -xzf lsp/.toolchain/sdk.tar.gz -C "$pkg" --strip-components=1 rattle/notices
fi
mkdir "$pkg/notices/xymoxy"
install -m644 -t "$pkg/notices/xymoxy" build/arm64/{LICENSE,NOTICE}
runtime=$(pack "$pkg" "$sdk/lib" notices | sha256sum)
[[ ${runtime%% *} == f18318e97399ee99a63f3bf83d8fa7174c44dffa7dc400a08b2d969c69d34abc ]] || {
    echo 'SDK interfaces, layouts, bodies or notices differ from the pinned Android SDK inputs' >&2
    exit 1
}

include 755 rattle build/arm64/arm64-link lsp/{dev.py,build/rattle-lsp,setup-proof.sh} \
    ports/android/setup-text.sh
include 644 LICENSE NOTICE ports/android/VERSION examples/{reading,studio,pulse}.rt lsp/{proof_host.py,tools/inputs.sh} \
    ports/arm64/build.py build/arm64/listings.rt sdk/ui/BUILD.bazel \
    sdk/ui/src/{lib,controls,database,device,gesture,host,http,json,motion,navigation,scene,screen,search,state}.rt
include 644 ports/android/{apk.py,app_files.py,incremental.py,relink.py,watch.py,DebugSigner.java,NativeManifest.xml} \
    ports/android/{activity,bridge,database,device,editor,http,images,jobs,llvm,masks,reload,text,vulkan}.c \
    ports/android/{activity,database,database_pages,device,editor,http,jobs,reload,vulkan}.h ports/android/src/DeviceActivity.java \
    ports/android/src/{display,egl,entry,frame,geometry,gles,gpu,heap,model,native,vulkan}.rt \
    ports/android/res/{values,values-night}/theme.xml ports/android/res/raw/{scene,blur}_{vert,frag}.glsl \
    ports/android/res/drawable/ic_{account_balance_wallet,airplanemode_active,arrow_back_ios_new,chevron_right}.xml \
    ports/android/res/drawable/ic_{history,photo_camera,security,tune}.xml

# Compile the signing host once, without keys or Android bytecode.
jar=${ANDROID_HOME:-$HOME/Android/Sdk}/build-tools/36.0.0/lib/apksigner.jar
javac --release 17 -encoding UTF-8 -g:none -proc:none -cp "$jar" \
    -d "$stage" "$pkg/ports/android/DebugSigner.java"
jar --create --file "$pkg/ports/android/DebugSigner.jar" --no-manifest --date=2000-01-01T00:00:00Z \
    -C "$stage" DebugSigner.class

# Build the two app-independent ARM64 debug renderers from the exact
# packaged sources. Neither target depends on an NDK, app or signing key.
(cd "$pkg" && python3 -ISB -c 'import sys; sys.path.insert(0,"ports/android"); import apk; apk.package_runtimes()')

pack "$stage" "$name" | gzip -n > "$stage/$name.tar.gz"
(cd "$stage" && sha256sum "$name.tar.gz" > SHA256SUMS)
read -r hash _ < "$stage/SHA256SUMS"
sed -e "s/^version=.*/version='$version'/" -e "s/^sha256=.*/sha256='$hash'/" \
    ports/android/install.sh > "$stage/install-android.sh"
(cd "$stage" && sha256sum install-android.sh >> SHA256SUMS)
if [[ ${1:-} == --windows ]]; then
    name=rattle-android-sdk-$version-windows-x86_64
    mv "$pkg" "$stage/$name"
    pkg=$stage/$name
    rm "$pkg/"{build/arm64/arm64-link,lsp/build/rattle-lsp,lsp/setup-proof.sh,lsp/proof_host.py,ports/android/setup-text.sh}
    include 644 rattle.cmd
    install -Dm644 -t "$pkg/notices/windows" ports/windows/licenses/{MinGW-w64,GCC-exception,GPL-3.0}
    install -m644 build/windows/arm64-link.exe "$pkg/build/arm64/"
    install -m644 build/windows/rattle-lsp.exe "$pkg/lsp/build/"
    python3 -ISB ports/windows/pack.py "$pkg"
    hash=$(sha256sum < "$stage/$name.zip")
    sed -e "s/^version = .*/version = '$version'/" -e "s/^sha256 = .*/sha256 = '${hash%% *}'/" \
        ports/windows/install.py > "$stage/install-android.py"
    (cd "$stage" && sha256sum "$name.zip" install-android.py >> SHA256SUMS)
    mv "$stage/$name.zip" "$stage/install-android.py" "$dest/"
fi
mv "$stage/"*.tar.gz "$stage/SHA256SUMS" "$stage/install-android.sh" "$dest/"
cat "$dest/SHA256SUMS"
