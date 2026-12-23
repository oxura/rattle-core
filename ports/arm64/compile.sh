#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Runs only in setup.sh's sandbox. Use upstream's graph and generated sources.
set -euo pipefail
source bootstrap/steps.sh
generate_sources
libs=core,os,access,heap,global,alloc,std
inputs=()
bodies=()
declare -A seen
mkdir build/host

# Cross-compile the tools as well as the user's program. These bodies are
# linked below by the x86-64 linker built from the very same sources.
host_crate() {
    local kind=$1 crate=$2 root=$3 dep
    shift 3
    local flags=(--threads 4 --library-crates "$libs" --crate-name "$crate")
    for dep in "$@"; do
        flags+=(--interface "build/$dep.rti" --codegen-interface "build/$dep.rtc")
    done
    if [[ $kind == lib ]]; then
        rattle interface "${flags[@]}" --output "build/$crate.rti" --codegen-output "build/$crate.rtc" "$root"
    fi
    rattle bodies "${flags[@]}" --output "build/$crate.rtb" "$root"
}
for c in ${libs//,/ }; do
    inputs+=("$c=/sdk/lib/$c.rti")
    ln -s /sdk/lib/"$c".{rti,rtc} build/
    bodies+=("/sdk/lib/$c.rtb")
    seen[$c]=1
done
# Keep std's original crate name, interfaces, layouts and version checks. Only
# programs linked against the Android entry point consume this implementation.
android=(--threads 4 --library-crates "$libs" --crate-name std)
for label in $(dependencies library/std); do
    c=$(name "$label")
    android+=(--interface "build/$c.rti" --codegen-interface "build/$c.rtc")
done
rattle bodies "${android[@]}" --output build/android-std.rtb /android-std/lib.rt

for label in $(crates compiler/cli) $(crates /arm64:arm64_macos) \
             $(crates compiler/backend/passes/optimize:mir_optimizer) \
             $(crates compiler/backend/passes/optimize/apply); do
    c=$(name "$label")
    [[ -z ${seen[$c]:-} ]] || continue
    seen[$c]=1
    path=$(root "$label")
    deps=()
    for dep in $(dependencies "$label"); do deps+=("$(name "$dep")"); done
    inputs+=("$c=$path,$(IFS=,; echo "${deps[*]}")")
    host_crate lib "$c" "$path" "${deps[@]}"
    bodies+=("build/$c.rtb")
done

link_deps=(core std cli arm64_macos codegen limits mir_library object base pool mir_optimizer apply encoding driver engine files link_versions resolve)
rattle build --unproved --threads 4 --library-crates "$libs" --crate-name arm64_link \
    --output build/arm64-link "${inputs[@]}" "arm64_link=/port/src/main.rt,$(IFS=,; echo "${link_deps[*]}")"

host_crate bin arm64_link /port/src/main.rt "${link_deps[@]}"
host_crate bin rattle_front /port/src/frontend.rt core std cli mir_library pool
for name in arm64_link rattle_front; do
    build/arm64-link aarch64-linux "$name" "build/host/${name//_/-}" "${bodies[@]}" "build/$name.rtb"
done
if [[ ${1:-} == --windows ]]; then
    source /windows/emit.sh
fi
