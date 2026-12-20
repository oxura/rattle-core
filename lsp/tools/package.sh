#!/usr/bin/env bash
# Run after setup.sh and dev.py build in a clean checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
source tools/inputs.sh
export LC_ALL=C
umask 022
read -r _ version _ < <(./dev.py --version)
name=rattle-lsp-$version-linux-x86_64
dest=../dist
arch=x86_64
if [[ ${1:-} == --arm64 ]]; then
    arch=aarch64
    name=rattle-lsp-$version-experimental-linux-aarch64
    dest=../build/arm64/package
    shift
fi
[[ $# == 0 || ( $# == 1 && $1 == --local ) ]] || { echo "usage: $0 [--arm64] [--local]" >&2; exit 2; }
mkdir -p "$dest"
stage=$(mktemp -d "$dest/.package.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
pkg=$stage/$name
if [[ $arch == x86_64 ]]; then
    install -Dm755 build/rattle-lsp "$pkg/build/rattle-lsp"
    install -m755 setup-proof.sh "$pkg/"
    install -Dm644 tools/inputs.sh "$pkg/tools/inputs.sh"
else
    ../ports/arm64/build.py --server
    install -Dm755 ../build/arm64/aarch64-linux/rattle_lsp "$pkg/build/rattle-lsp-aarch64"
fi
install -m755 dev.py "$pkg/rattle-lsp"
install -m644 proof_host.py ../LICENSE ../NOTICE "$pkg/"

if [[ ${1:-} == --local ]]; then
    install -Dm644 -t "$pkg/.toolchain/rattle/lib" .toolchain/rattle/lib/{core,os,access,heap,global,alloc,std}.{rti,rtc}
    cp -R ../language/rattle/build/notices "$pkg/notices"
else
    verify "$sdk_sha" .toolchain/sdk.tar.gz
    mkdir -p "$pkg/.toolchain"
    tar --no-same-owner -xzf .toolchain/sdk.tar.gz -C "$pkg/.toolchain" \
        rattle/lib/{core,os,access,heap,global,alloc,std}.{rti,rtc} rattle/notices
    mv "$pkg/.toolchain/rattle/notices" "$pkg/notices"
fi

pack() {
    tar --format=gnu --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner \
        --mode='u+rwX,go+rX,go-w' -C "$1" -cf - "${@:2}"
}

# Both sources must ship the exact same SDK subset and license bundle.
runtime=$(pack "$pkg" .toolchain notices | sha256sum)
[[ ${runtime%% *} == 141e81daa7f3d32e713e675bc687ae97255dcb37f0594cb9861c4f1757a150be ]] || {
    echo 'SDK interfaces, layouts or notices differ from the pinned release inputs' >&2
    exit 1
}
pack "$stage" "$name" | gzip -n -9 > "$stage/$name.tar.gz"
if [[ $arch == aarch64 ]]; then
    (cd "$stage" && sha256sum "$name.tar.gz" > SHA256SUMS)
    mv "$stage/$name.tar.gz" "$stage/SHA256SUMS" "$dest/"
    cat "$dest/SHA256SUMS"
    exit 0
fi
sum=$(sha256sum < "$stage/$name.tar.gz")
sed -e "s/@VERSION@/$version/g" -e "s/@SHA256@/${sum%% *}/g" tools/install.sh.in > "$stage/install.sh"
(cd "$stage" && sha256sum "$name.tar.gz" install.sh > SHA256SUMS)
mv "$stage/$name.tar.gz" "$stage/install.sh" "$stage/SHA256SUMS" ../dist/
cat ../dist/SHA256SUMS
