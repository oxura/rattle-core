#!/usr/bin/env bash
# Linux x86-64 (AVX2). These are third-party builds, not Anthropic releases.
# dev.py runs the compiler and AnTT in separate, networkless build sandboxes.
set -euo pipefail
cd "$(dirname "$0")"
source tools/inputs.sh
check_host
mkdir -p .toolchain
cd .toolchain
fetch_sdk
fetch_source
archive antt.tar.gz 509ed75e6e466a3a7220822d75ddd119bac5bd3feea1ca69dd84c620b00d9859 \
    "$builds/rattle-x86_64-unknown-linux-musl.tar.gz"
tar --no-same-owner -xzf sdk.tar.gz rattle/bin/rattle rattle/lib
tar --no-same-owner -xzf antt.tar.gz --strip-components=1 -C rattle/bin rattle-x86_64-unknown-linux-musl/antt
verify "$compiler_sha" rattle/bin/rattle
verify d0c5009a2caf3a12c0257a93821281ee17e197efe77560d6b2658cbfbcccb6fe rattle/bin/antt

# Keep the layout of relative symlinks. Do not unpack the proof corpus.
mkdir -p sources
tar --no-same-owner -xzf source.tar.gz --strip-components=1 -C sources \
    --exclude='*/proofs' --exclude='*/proving' --exclude='*/tests' \
    "rattle-$rev"/rattle/{compiler,tools/format,logic/semantics,antt/lib,third_party} \
    "rattle-$rev"/antt/{lib,third_party}
