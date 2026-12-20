#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")"
source ../../lsp/tools/inputs.sh
sdk=../../lsp/.toolchain/rattle
compiler=$sdk/bin/rattle
[[ -x $compiler ]] || { echo 'Run ./lsp/setup.sh from the repository root first.' >&2; exit 1; }
if (( $# > 1 )) || [[ $# == 1 && $1 != --test ]]; then
    echo "usage: $0 [--test]" >&2
    exit 2
fi
if (( ! $# )); then
    pkg-config --atleast-version=3.2.0 sdl3 || { echo 'Install the SDL3 development package.' >&2; exit 1; }
fi

mkdir -p build
exec 9>build/.lock
flock 9
rpui=ae40c408f9b067586773701397634d4dff2b9502
archive build/rpui.tar.gz 0764da3735ea3267de7de75e3c3fdff92658b381cbadbf605c1a6538f882e73a \
    "https://codeload.github.com/avias8/rpui/tar.gz/$rpui"
archive build/Inter-OFL.txt 262481e844521b326f5ecd053e59b98c8b2da78c8ee1bdbb6e8174305e54935a \
    https://raw.githubusercontent.com/rsms/inter/e3a3d4c57d5ecc01453a575621882a384c1995a3/LICENSE.txt
work=$(mktemp -d build/work.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
# Never run a dependency's build scripts or download its compiler.
tar --no-same-owner -xzf build/rpui.tar.gz -C "$work" --strip-components=1 \
    "rpui-$rpui"/{crates/rpui,assets,NOTICE,LICENSE}
lib=$work/crates/rpui/src/lib.rt
stock=../warehouse/src/inventory.rt
base=(--library-crates core,os,access,heap,global,alloc,std --threads 4)
sdk_crates=(core os access heap global alloc std)

if [[ ${1:-} == --test ]]; then
    tar --no-same-owner -xzf build/rpui.tar.gz -C "$work" --strip-components=1 \
        "rpui-$rpui"/{examples/dashboard,examples/showcase,docs/screenshots}
    crates=()
    for c in "${sdk_crates[@]}"; do crates+=("$c=$sdk/lib/$c.rti"); done
    compile=("$compiler" build --unproved -O3 "${base[@]}" "${crates[@]}" "rpui=$lib,core,std")
    "${compile[@]}" --crate-name showcase --output "$work/showcase" \
        "dashboard=$work/examples/dashboard/src/lib.rt,core,std,rpui" \
        "showcase=$work/examples/showcase/src/main.rt,core,std,rpui,dashboard"
    "$work/showcase" --check "$work/docs/screenshots" "$work/assets/inter.rpfont"
    "${compile[@]}" --crate-name check --output "$work/check" \
        "inventory=$stock,core" check=src/check.rt,core,std,inventory,rpui
    "$work/check" "$work/assets/inter.rpfont" build
else
    # A foreign image requires explicit objects, imports and a final Rattle link.
    objects=()
    for c in "${sdk_crates[@]}"; do objects+=("$sdk/lib/$c.rto"); done
    crate() {
        local name=$1 root=$2 dep dir
        local -a flags=("${base[@]}" --crate-name "$name") bodies=("$sdk/lib/core.rtb")
        for dep in "${@:3}"; do
            dir=$sdk/lib
            if [[ $dep == rpui || $dep == inventory ]]; then dir=$work; fi
            flags+=(--interface "$dir/$dep.rti" --codegen-interface "$dir/$dep.rtc")
            case $dep in
                core) ;;
                std) bodies+=("$sdk"/lib/{os,access,heap,global,alloc,std}.rtb) ;;
                *) bodies+=("$dir/$dep.rtb") ;;
            esac
        done
        if [[ $name != desk ]]; then
            "$compiler" interface "${flags[@]}" --output "$work/$name.rti" --codegen-output "$work/$name.rtc" "$root"
        fi
        "$compiler" bodies "${flags[@]}" --output "$work/$name.rtb" "$root"
        "$compiler" object "${base[@]}" --crate-name "$name" --output "$work/$name.rto" -O3 "$work/$name.rtb" "${bodies[@]}"
        objects+=("$work/$name.rto")
    }
    crate inventory "$stock" core
    crate rpui "$lib" core std
    crate desk src/main.rt core std inventory rpui
    "$compiler" imports --crate-name desk --output "$work/imports.o" "${objects[@]}"
    read -ra sdl_flags <<<"$(pkg-config --cflags --libs sdl3)"
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra "$work/imports.o" sdl.c "${sdl_flags[@]}" -o "$work/image"
    "$compiler" link --unproved --crate-name desk --image "$work/image" --output "$work/desk" "${objects[@]}"
    mv -f "$work/desk" build/desk
fi
# Keep the same library sources visible to the language server after the build.
mkdir -p build/rpui
cp -R "$work/crates/rpui/src" build/rpui/
cp "$work/assets/inter.rpfont" "$work/LICENSE" "$work/NOTICE" build/
