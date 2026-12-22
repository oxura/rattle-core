#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Exercise the generated artifacts only; no checkout or Android device at runtime.
set -euo pipefail
cd "$(dirname "$0")/../../../build/android/package"
sha256sum -c SHA256SUMS
kit=$PWD
read -r _ file < SHA256SUMS
archive=$kit/$file
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export RATTLE_PREFIX="$tmp/Android kit"
export PATH="$RATTLE_PREFIX/bin:$PATH"
cd "$tmp"
install_kit() { bash "$kit/install-android.sh" "$1"; }
reject() {
    if "$@" > log 2>&1; then echo "unexpectedly accepted: $*" >&2; exit 1; fi
}

printf 'broken' > invalid.tar.gz
reject install_kit invalid.tar.gz
grep -q 'SHA-256 mismatch' log
test ! -e "$RATTLE_PREFIX/bin/rattle"
printf 'unrelated' > "$RATTLE_PREFIX/bin/rattle"
reject install_kit "$archive"
grep -qx unrelated "$RATTLE_PREFIX/bin/rattle"
rm "$RATTLE_PREFIX/bin/rattle"
install_kit "$archive"
sdk=$RATTLE_PREFIX/lib/rattle/current
test ! -e "$sdk/lsp/.toolchain/rattle/bin/rattle"
test ! -e "$sdk/build/android/debug.p12"
rattle doctor
export ANDROID_HOME=${ANDROID_HOME:-$HOME/Android/Sdk}
ANDROID_HOME=$tmp/empty reject rattle doctor
grep -q -- '--install-android' log
rattle new print --template studio
cd print
rattle check
cp main.rt good
printf '\npub fn broken() -> bool { 7u32 }\n' >> main.rt
reject rattle check
grep -q 'bool' log
mv good main.rt
rattle build apk
apk=build/print-arm64-v8a-debug.apk
signer=$ANDROID_HOME/build-tools/36.0.0/apksigner
"$signer" verify "$apk"
cp "$apk" expected
sha256sum "$sdk/build/android/debug.p12" > key.sha
install_kit "$archive"
sha256sum -c key.sha
# Neither a damaged output nor a broken cache record may count as signed.
printf 'damaged' > "$apk"
rattle build apk
cmp expected "$apk"
printf 'truncated' > "$sdk/build/android/objects/signed.apk.cache"
rattle build apk
cmp expected "$apk"
printf 'gallery = true\n' >> rattle.toml
rattle build apk
"$signer" verify "$apk"
python3 -ISB - "$apk" "$sdk" <<'PY'
import sys, zipfile
from pathlib import Path
with zipfile.ZipFile(sys.argv[1]) as apk:
    assert apk.read('classes.dex') == (Path(sys.argv[2]) / 'sdk/android/device.dex').read_bytes()
PY
rattle build apk --no-cache
"$signer" verify "$apk"
rattle build apk --release
reject "$signer" verify build/print-arm64-v8a-release-unsigned.apk
grep -q 'DOES NOT VERIFY' log
printf 'invalid' > "$sdk/sdk/android/ui.rti"
reject rattle check
reject install_kit "$archive"
grep -q 'modified installation' log
echo 'Passed: offline installation, templates, checks, signatures, device bridge and damaged artifacts'
