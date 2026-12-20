#!/usr/bin/env bash
# The default uses third-party builds. --local builds the SDK without a download.
set -euo pipefail
repo=$(cd "$(dirname "$0")" && pwd)
source "$repo/tools/inputs.sh"
check_host
[[ -f $repo/../language/rattle/compiler/driver/BUILD.bazel ]] || {
    echo 'Missing language sources. Use a full checkout of the repository.' >&2
    exit 1
}
mkdir -p "$repo/.toolchain"
if (( $# )); then
    [[ $# == 3 && $1 == --local ]] || { echo "usage: $0 [--local RATTLE ANTT]" >&2; exit 2; }
    dest=$repo/.toolchain/rattle
    [[ ! -e $dest ]] || { echo "Use a clean checkout for a local SDK: $dest already exists" >&2; exit 1; }
    stage=$(mktemp -d "$repo/.toolchain/sdk.XXXXXXXX")
    trap 'rm -rf -- "$stage"' EXIT
    install -Dm755 "$2" "$stage/bin/rattle"
    install -Dm755 "$3" "$stage/bin/antt"
    mkdir "$stage/lib"
    bwrap --unshare-all --die-with-parent --new-session --clearenv --dev /dev --proc /proc --tmpfs /tmp \
        --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
        --setenv PATH /usr/bin --ro-bind "$repo/../language" /up --chdir /up/rattle \
        --ro-bind "$stage/bin" /tools --bind "$stage/lib" /out \
        --ro-bind "$repo/tools/sdk.sh" /sdk.sh /bin/bash /sdk.sh
    mv -T "$stage" "$dest"
    exit 0
fi
cd "$repo/.toolchain"
fetch_sdk
archive antt.tar.gz 509ed75e6e466a3a7220822d75ddd119bac5bd3feea1ca69dd84c620b00d9859 \
    "$builds/rattle-x86_64-unknown-linux-musl.tar.gz"
tar --no-same-owner -xzf sdk.tar.gz rattle/bin/rattle rattle/lib
tar --no-same-owner -xzf antt.tar.gz --strip-components=1 -C rattle/bin rattle-x86_64-unknown-linux-musl/antt
verify "$compiler_sha" rattle/bin/rattle
verify d0c5009a2caf3a12c0257a93821281ee17e197efe77560d6b2658cbfbcccb6fe rattle/bin/antt
