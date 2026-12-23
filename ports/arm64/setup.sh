#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")/../.."
source lsp/tools/inputs.sh
if [[ $# != 0 && ( $# != 1 || $1 != --windows ) ]]; then echo "usage: $0 [--windows]" >&2; exit 2; fi
check_host
[[ -x lsp/.toolchain/rattle/bin/rattle ]] || { echo 'Run ./lsp/setup.sh first.' >&2; exit 1; }
mkdir -p build/arm64 language/rattle/build
out=$PWD/build/arm64
exec 9>"$out/.lock"
flock 9
work=$(mktemp -d "$out/setup.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

# Fetch only the emitter and its test inputs. No fork CLI, bootstrap or binaries.
commit=f303a4ba99bf85ee89e3bea5788657ffcc01db6b
pin=bb463469e53c4c5bf58261eca1fbbf08a28a24f9c2ec4bcd799a46da88acb10f
tarball=$out/xymoxy-$commit.tar
if [[ ! -f $tarball ]]; then
    git init -q "$work/git"
    git -C "$work/git" remote add origin https://github.com/xymoxy/rattle.git
    git -C "$work/git" fetch -q --no-tags --depth=1 --filter=blob:none origin "$commit"
    paths=(rattle/compiler/backend/arm64 rattle/bootstrap/macos/tests LICENSE NOTICE)
    git -C "$work/git" checkout -q "$commit" -- "${paths[@]}"
    git -C "$work/git" -c tar.umask=0002 archive --format=tar "$commit" "${paths[@]}" > "$work/source.tar"
    verify "$pin" "$work/source.tar"
    mv "$work/source.tar" "$tarball"
else
    verify "$pin" "$tarball"
fi
mkdir "$work/src" "$work/gen"
# Build only target bodies. The compiler, editor and Linux tests still use the pinned SDK.
cp -RL language/rattle/library/std/src "$work/std"
patch --batch --fuzz=0 --quiet -d "$work/std" -p1 < ports/android/std.patch
tar --no-same-owner -xf "$tarball" -C "$work/src"
patch --batch --fuzz=0 --quiet -d "$work/src" -p1 < ports/arm64/vtable.patch
patch --batch --fuzz=0 --quiet -d "$work/src" -p1 < ports/arm64/codegen.patch
# Keep the emitter's internal buffers private. Add our output mode only in this build.
backend=$work/src/rattle/compiler/backend/arm64/src
cp ports/arm64/src/scalar.rt "$backend/"
mkdir -p "$backend/scalar" "$backend/emit"
cp ports/arm64/src/loops.rt "$backend/emit/"
cp ports/arm64/src/scalar_cache.rt "$backend/scalar/cache.rt"
cp ports/arm64/src/scalar_elf.rt "$backend/scalar/elf.rt"
# Serialize the same checked MIR as the compiler, without a second wire format.
sed -i '/^    deps = \[$/a\        "//compiler/encoding",' "$backend/../BUILD.bazel"
printf '\n// Modified by rattle-lsp contributors: freestanding C entry.\npub mod scalar;\n' >> "$backend/lib.rt"
# Overlay an empty build directory. Never consume or mutate a live bootstrap.
# Debian's awk symlink traverses /etc/alternatives, outside the sandbox.
bwrap --unshare-all --die-with-parent --new-session --clearenv --proc /proc --dev /dev --tmpfs /tmp \
    --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
    --ro-bind "$(realpath "$(command -v awk)")" /tools/awk --setenv PATH /tools:/sdk/bin:/usr/bin \
    --ro-bind "$PWD/lsp/.toolchain/rattle" /sdk --setenv ANTT_HOME /up/antt \
    --ro-bind "$PWD/language" /up --bind "$work/gen" /up/rattle/build \
    --ro-bind "$work/src/rattle/compiler/backend/arm64" /arm64 \
    --ro-bind "$work/std" /android-std --ro-bind "$PWD/ports/arm64" /port --ro-bind "$PWD/ports/windows" /windows \
    --ro-bind "$PWD/lsp/src" /server --chdir /up/rattle /bin/bash /port/compile.sh "$@"
if [[ ${1:-} == --windows ]]; then
    mkdir -p build/windows
    mv -f "$work/gen/"{arm64-link,rattle-lsp}.sections build/windows/
fi
mv -f "$work/gen/compiler/backend/abi/tables/listings/src/lib.rt" "$out/listings.rt"
cp -R "$work/src/rattle/bootstrap/macos/tests" "$out/"
cp "$work/src/"{LICENSE,NOTICE} "$out/"
mkdir -p "$out/host"
mv -f "$work/gen/host/"{arm64-link,rattle-front} "$out/host/"
mv -f "$work/gen/"{android-std.rtb,arm64-link} "$out/"
echo 'Built the x86-64 cross-linker and Linux ARM64 host tools in build/arm64 (experimental, unproved)'
