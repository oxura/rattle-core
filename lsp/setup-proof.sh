#!/usr/bin/env bash
# A checkout supplies its own logic sources. The installed package needs the archive.
set -euo pipefail
[[ $# -le 2 ]] || { echo "usage: $0 [[source.tar.gz] checked.tar.gz]" >&2; exit 2; }
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# shellcheck source=tools/inputs.sh
source "$repo/tools/inputs.sh"
check_host
ready=${RATTLE_PROOF_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/rattle-lsp/proof-3237c14}
[[ $ready == /* ]] || { echo 'RATTLE_PROOF_DIR must be absolute' >&2; exit 2; }

source_archive=
checked=
if [[ $# == 2 ]]; then
    source_archive=$(realpath "$1")
    verify "$source_sha" "$source_archive"
    shift
fi
if [[ $# == 1 ]]; then
    checked=$(realpath "$1")
    verify "$checked_sha" "$checked"
fi
compiler=$repo/.toolchain/rattle/bin/rattle
if [[ -f $ready/logic/hashes && ( -f $compiler || -f $ready/rattle ) ]]; then
    exec python3 -I "$repo/proof_host.py" "$ready"
fi

umask 077
mkdir -p "$(dirname "$ready")"
# Only stage the final environment on the destination filesystem so it can
# be renamed atomically. Keep the much larger source checkout off that mount.
work=$(mktemp -d "$(dirname "$ready")/.rattle-proof.XXXXXXXX")
upstream=
trap 'rm -rf -- "$work" "$upstream"' EXIT
# Keep the base installation read-only. A checkout already has a verified SDK;
# an installed launcher downloads it into temporary storage only on request.
mkdir -p "$work/env"
if [[ -f $compiler ]]; then
    verify "$compiler_sha" "$compiler"
    archives=$repo/.toolchain
    mkdir -p "$work/env/sdk/lib"
    cp "$archives"/rattle/lib/{core,os,access,heap,global,alloc,std}.{rti,rtc} "$work/env/sdk/lib/"
else
    archives=$work
    (cd "$archives"; fetch_sdk)
    tar --no-same-owner -xzf "$archives/sdk.tar.gz" --strip-components=2 -C "$work/env" rattle/bin/rattle
    mkdir -p "$work/env/sdk/lib"
    tar --no-same-owner -xzf "$archives/sdk.tar.gz" --strip-components=2 -C "$work/env/sdk/lib" \
        rattle/lib/{core,os,access,heap,global,alloc,std}.{rti,rtc}
    verify "$compiler_sha" "$work/env/rattle"
    if [[ -f $ready/logic/hashes ]]; then
        # Reuse a cache prepared from a source checkout.
        mv -Tn "$work/env/rattle" "$ready/rattle"
        python3 -I "$repo/proof_host.py" "$ready"
        exit 0
    fi
fi
if [[ -z $checked ]]; then
    (cd "$archives"; archive checked.tar.gz "$checked_sha" "$builds/checked.tar.gz")
    checked=$archives/checked.tar.gz
fi
if [[ -z $source_archive && -f $repo/src/main.rt ]]; then
    sources=$repo/../language
else
    if [[ -z $source_archive ]]; then
        (cd "$archives"; fetch_source)
        source_archive=$archives/source.tar.gz
    fi
    upstream=$(mktemp -d "${TMPDIR:-/tmp}/rattle-upstream.XXXXXXXX")
    tar --no-same-owner -xzf "$source_archive" -C "$upstream" \
        "rattle-$rev"/rattle/{bootstrap/steps.sh,bazel,antt,logic,third_party} \
        "rattle-$rev"/antt/{lib,port,third_party} \
        "rattle-$rev"/x86-model/{x86,x86-user,third_party}
    sources=$upstream/rattle-$rev
fi
mkdir -p "$work/env/logic"

# Materialize the symlinked sources and generated Linux call table as regular
# files, so the prover doesn't need the source checkout or a host toolchain.
# Debian's /usr/bin/awk points outside /usr via /etc/alternatives.
bwrap --unshare-all --die-with-parent --new-session --clearenv --dev /dev --tmpfs /tmp \
    --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
    --ro-bind "$(realpath "$(command -v awk)")" /tools/awk --setenv PATH /tools:/usr/bin \
    --ro-bind "$sources" /up --chdir /up/rattle \
    --bind "$work/env/logic" /logic /bin/bash -eo pipefail <<'GENERATE'
source bootstrap/steps.sh
mkdir -p /tmp/call/src
write_call_table /tmp/call/src
sed -En 's|.*"//([^"]+)": "([^"]+)".*|\1 \2|p' bazel/BUILD.bazel |
while read -r label name; do
  case "$label" in
    antt:std) folder=antt/lib;;
    antt:native) folder=antt/lib/native;;
    antt:text) folder=antt/lib/native-text;;
    antt:reals) folder=antt/lib/reals;;
    antt:*) folder=antt/port/${label#antt:};;
    logic/linux/table) folder=/tmp/call;;
    logic/*) folder=$label;;
    *) continue;;
  esac
  files=$(find -L "$folder/src" -name '*.antt' -printf '%P\n' | sort)
  mkdir "/logic/$name"
  (cd "$folder/src" && cp -L --parents -- $files "/logic/$name")
  bash bazel/hash_library.sh "$name" "/logic/$name" $files >> /logic/hashes
  printf '%s=/logic/%s\n' "$name" "$name" >> /logic/libraries
done
GENERATE

# The release contains one tar per Bazel action. Read it once, taking only
# checked Linux logic and the proof inputs of the seven pinned SDK crates.
python3 -I - "$checked" "$work/env" <<'EXTRACT'
from pathlib import Path
import re
import shutil
import sys
import tarfile

linux = 'checked/14907df3b95b7166f63955715e0ac3f0e70c463bf953463ce060a34268a09e10.tar'
library = re.compile(r'library/(core|os|access|heap|global|alloc|std)/\1\.(theorem|contracts(\.(below|layouts|records))?)')
with tarfile.open(sys.argv[1], 'r|gz') as release:
    for member in release:
        if not member.isfile():
            continue
        with tarfile.open(mode='r|', fileobj=release.extractfile(member)) as action:
            for item in action:
                if not item.isfile():
                    continue
                if member.name == linux and item.name.startswith('bazel/checked_linux_logic/'):
                    path = Path('checked') / item.name.removeprefix('bazel/checked_linux_logic/')
                elif library.fullmatch(item.name):
                    path = Path(item.name)
                else:
                    continue
                if path.is_absolute() or '..' in path.parts:
                    sys.exit(f'unsafe archive path: {item.name}')
                target = Path(sys.argv[2]) / path
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open('xb') as out:
                    shutil.copyfileobj(action.extractfile(item), out)
EXTRACT
python3 -I "$repo/proof_host.py" "$work/env"
mv -T "$work/env" "$ready"
printf 'Proof inputs installed in %s\n' "$ready"
