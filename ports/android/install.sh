#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# package.sh pins the version and digest in the release copy.
set -euo pipefail
version=''
sha256=''
fail() { echo "rattle: $*" >&2; exit 1; }

install_android() {
    [[ $sha256 =~ ^[a-f0-9]{64}$ ]] || fail 'use install-android.sh from a release or run ports/android/package.sh first'
    [[ $# -le 1 ]] || fail 'usage: bash install-android.sh [archive.tar.gz]'
    prefix=${RATTLE_PREFIX:-$HOME/.local}
    [[ $prefix == /* ]] || fail 'RATTLE_PREFIX must be an absolute path'
    umask 077
    unset TAR_OPTIONS GZIP
    lib=$prefix/lib/rattle
    bin=$prefix/bin/rattle
    target=../lib/rattle/current/rattle
    mkdir -p "$lib" "$prefix/bin"
    exec 9<"$lib"
    flock 9
    if [[ -e $bin || -L $bin ]]; then
        [[ -L $bin && $(readlink "$bin") == "$target" ]] || fail "refusing to replace $bin"
    fi
    if [[ -e $lib/current || -L $lib/current ]]; then
        [[ -L $lib/current && $(readlink "$lib/current") =~ ^[0-9.]+(-rc\.[0-9]+)?-[a-f0-9]{16}$ ]] ||
            fail "refusing to replace $lib/current"
    fi
    stage=$(mktemp -d "$lib/.install.XXXXXXXX")
    trap 'rm -rf -- "$stage"' EXIT
    name=rattle-android-sdk-$version-linux-x86_64
    if [[ $# == 1 ]]; then
        cp -- "$1" "$stage/sdk.tar.gz"
    else
        curl --proto '=https' -fsSL --connect-timeout 20 --speed-time 60 --speed-limit 1024 \
            "https://github.com/oxura/rattle-lsp/releases/download/android-v$version/$name.tar.gz" -o "$stage/sdk.tar.gz"
    fi
    sum=$(sha256sum < "$stage/sdk.tar.gz")
    [[ ${sum%% *} == "$sha256" ]] || fail 'Android SDK archive SHA-256 mismatch'
    tar --no-same-owner -xzf "$stage/sdk.tar.gz" -C "$stage"
    # shellcheck source=../../lsp/tools/inputs.sh
    source "$stage/$name/lsp/tools/inputs.sh"
    check_host
    id=$version-${sha256:0:16}
    dest=$lib/$id
    if [[ -e $dest || -L $dest ]]; then
        [[ -d $dest && ! -L $dest ]] || fail "refusing to replace $dest"
        # The local key and build caches are not distribution files. Preserve
        # them on a repeat installation without accepting modified kit files.
        (cd "$stage/$name" && find . -type f -exec sha256sum {} +) > "$stage/files"
        (cd "$dest" && sha256sum --quiet -c "$stage/files") || fail "modified installation: $dest"
    else
        mv -T "$stage/$name" "$dest"
    fi
    (
        cd "$stage"
        "$dest/rattle" new probe --template studio >/dev/null
        cd probe
        "$dest/rattle" check > "$stage/check" || { cat "$stage/check" >&2; exit 1; }
    )
    ln -s "$id" "$stage/selected"
    if [[ ! -L $bin ]]; then ln -sT "$target" "$bin"; fi
    mv -Tf "$stage/selected" "$lib/current"
    "$bin" --version
    printf 'Installed %s\nNext: add %s to PATH and run rattle doctor\n' "$bin" "$prefix/bin"
}

install_android "$@"
