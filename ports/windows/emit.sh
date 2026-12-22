# SPDX-License-Identifier: Apache-2.0
# Sourced inside the ARM64 bootstrap sandbox. Keep the host MIR identical;
# only the build-time emitter gets the Win32 runtime and image layout.
mkdir -p build/windows
cp -r compiler/backend/{runtime,link} build/windows/
patch --batch --fuzz=0 --quiet -d build/windows -p1 < /windows/runtime.patch
for label in $(crates tools/format); do
    c=$(name "$label")
    [[ -z ${seen[$c]:-} ]] || continue
    seen[$c]=1
    deps=()
    for dep in $(dependencies "$label"); do deps+=("$(name "$dep")"); done
    host_crate lib "$c" "$(root "$label")" "${deps[@]}"
    bodies+=("build/$c.rtb")
done
host_crate bin rattle_lsp /server/main.rt core std base syntax format driver files engine file_header limits pool resolve types typeck mir_library link_versions traits

declare -A emitted
inputs=()
for c in ${libs//,/ }; do emitted[$c]=yes; inputs+=("$c=/sdk/lib/$c.rti"); done
for label in $(crates compiler/cli) $(crates compiler/backend/build:backend); do
    c=$(name "$label")
    [[ -z ${emitted[$c]:-} ]] || continue
    emitted[$c]=yes
    path=$(root "$label")
    if [[ $c == link || $c == runtime ]]; then path=build/windows/$c/src/lib.rt; fi
    deps=()
    for dep in $(dependencies "$label"); do deps+=("$(name "$dep")"); done
    inputs+=("$c=$path,$(IFS=,; echo "${deps[*]}")")
done
rattle build --unproved --threads 6 --library-crates "$libs" --crate-name win_emit --output build/win-emit \
    "${inputs[@]}" 'win_emit=/windows/emit.rt,core,std,base,backend,cli,codegen,limits,mir_library,pool'
for name in arm64_link rattle_lsp; do
    build/win-emit "$name" "build/${name//_/-}.sections" "${bodies[@]}" "build/$name.rtb"
done
