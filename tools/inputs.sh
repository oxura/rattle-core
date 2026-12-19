#!/usr/bin/env bash
# Shared by setup.sh and setup-proof.sh. Input hashes are for exact bytes,
# including the GitHub-generated archive; do not silently accept a repack.
readonly rev=3237c1496bb7566637d2bacf51c67d8c984d4e56
readonly builds=https://github.com/suryarajendhran/rattle-builds/releases/download/rattle-3237c1496
readonly source_sha=4e5d430bc3da0ac290af65d97899923e08cb2941e95258d198666c8b752446f0
readonly sdk_sha=4d1c2af7b9edb14b70ed5a2db8db6e2b75b8c9723425e0686201b0b14277f7ad
readonly compiler_sha=f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0
readonly checked_sha=5e7eba556b6e8ea40790132df99c77328b25a58ea0beb02f2bbf1f9613d0f785

check_host() {
    if [[ $(uname -sm) != 'Linux x86_64' ]] || ! grep -qw avx2 /proc/cpuinfo; then
        echo 'rattle-lsp needs x86-64 Linux with AVX2. See docs/platforms.md for remote use.' >&2
        exit 1
    fi
    python3 -I -c 'import os, sys; sys.exit(0 if sys.version_info >= (3, 11) and hasattr(os, "pidfd_open") else "Python 3.11+ with pidfd_open is required")'
    if ! bwrap --unshare-all --die-with-parent --ro-bind / / -- /bin/true; then
        echo 'Install bubblewrap and check unprivileged user namespace support.' >&2
        exit 1
    fi
}

verify() {
    local sum
    sum=$(sha256sum < "$2")
    [[ ${sum%% *} == "$1" ]] || { echo "SHA-256 mismatch: $2" >&2; exit 1; }
}

archive() {
    if [[ -f $1 ]]; then
        verify "$2" "$1"
    else
        echo "Downloading $1" >&2
        curl --proto '=https' --connect-timeout 20 --speed-limit 1024 --speed-time 60 -fsSL "$3" -o "$1.part"
        verify "$2" "$1.part"
        mv "$1.part" "$1"
    fi
}

fetch_source() {
    archive source.tar.gz "$source_sha" "https://codeload.github.com/anthropics/rattle/tar.gz/$rev"
}

fetch_sdk() {
    archive sdk.tar.gz "$sdk_sha" \
        https://github.com/oh-meh/rattle-unofficial-build/releases/download/3237c14-1/rattle-3237c14-x86_64-linux.tar.gz
}
