#!/usr/bin/env bash
# Run by setup.sh in a networkless sandbox, with only /out writable.
# Use the bootstrap's crate order and the optimized library layout of bazel/rules.bzl.
set -euo pipefail
source bootstrap/steps.sh

for crate in $(crates library/std); do
    c=$(name "$crate")
    common=(--threads 4 --library-crates core,os,access,heap,global,alloc,std --crate-name "$c")
    inputs=()
    for dep in $(dependencies "$crate"); do
        base=/out/$(name "$dep")
        inputs+=(--interface "$base.rti" --codegen-interface "$base.rtc")
    done
    inputs+=("$(root "$crate")")
    /tools/rattle interface "${common[@]}" --output "/out/$c.rti" --codegen-output "/out/$c.rtc" "${inputs[@]}"
    /tools/rattle bodies "${common[@]}" --output "/out/$c.rtb" --export-output "/out/$c.rtg" "${inputs[@]}"
    below=()
    for dep in $(crates "$crate" | sed '$d'); do
        below+=("/out/$(name "$dep").rtb")
    done
    /tools/rattle object "${common[@]}" --output "/out/$c.rto" -O3 "/out/$c.rtb" "${below[@]}"
    ln -s "$c.rto" "/out/$c.rts"
done
