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
install_kit() { python3 -ISB "$kit/install-android.py" --offline "$@"; }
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
full=${ANDROID_HOME:-$HOME/Android/Sdk}
export ANDROID_HOME=$tmp/minimal
mkdir "$ANDROID_HOME"
for dir in platform-tools build-tools platforms; do ln -s "$full/$dir" "$ANDROID_HOME/$dir"; done
rattle doctor
python3 -ISB "$kit/install-android.py" --setup
reject python3 -ISB "$kit/install-android.py" --setup --offline
reject rattle doctor --full
grep -q 'ndk;28' log
ANDROID_HOME=$tmp/empty reject rattle doctor
grep -q -- '--install-android' log
rattle new book
(
    cd book
    ANDROID_HOME=$tmp/empty rattle test
    rattle search --file main.rt --source 'Log 5 minutes' --kind method > hit.json
    target=$(python3 -c 'import json; row, = json.load(open("hit.json"))["results"]; print(row["id"])')
    rattle inspect "$target" | python3 -c 'import json,sys; assert json.load(sys.stdin)["entity"]["name"] == "button"'
    rattle context "$target" --max-bytes 4096 | python3 -c 'import json,sys; assert "Log 5 minutes" in str(json.load(sys.stdin)["context"])'
    rattle context --ui 'Добавить 5 минут' --max-bytes 2048 | python3 -c '
import json, sys
c = json.load(sys.stdin)["context"]
assert c[0]["variant"].endswith("Action::Read") and "minutes += 5" in c[1]["fragment"], c'
    rattle impact update | python3 -c '
import json, sys
t, = json.load(sys.stdin)["tests"]["candidates"]
assert t["root"] == "test.rt" and t["checked"], t'
    printf '\nfn unused() { let _ = "Log 5 minutes"; }\n' >> main.rt
    reject rattle context --ui 'Log 5 minutes'
    grep -q 'ambiguous' log
    printf '#![dialect(Rust)]\nfn main() { assert!(false); }\n' > test.rt
    reject rattle test
    grep -q 'panicked' log
    rm test.rt
    reject rattle test
    grep -q 'add test.rt' log
    test ! -e build
)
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
python3 -ISB - "$apk" <<'PY'
import sys, zipfile
with zipfile.ZipFile(sys.argv[1]) as apk:
    assert 'lib/arm64-v8a/librattle_host.so' in apk.namelist()
    assert 'classes.dex' not in apk.namelist()
PY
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
# A Java runtime with neither javac nor a base class-data archive must
# sign real APKs too. A signature cache hit would not exercise startup.
if command -v jlink >/dev/null; then
    jlink --add-modules java.se,jdk.crypto.ec,jdk.unsupported,jdk.zipfs --output "$tmp/jre"
    PATH="$tmp/jre/bin:$PATH" rattle build apk --no-cache
    "$signer" verify "$apk"
fi
rattle build apk --vulkan --release --no-cache
reject "$signer" verify build/print-arm64-v8a-release-unsigned.apk
grep -q 'DOES NOT VERIFY' log
printf 'gallery = true\n' >> rattle.toml
reject rattle doctor
grep -q 'ndk;28' log
reject rattle build apk
grep -q -- '--full' log
export ANDROID_HOME=$full
rattle doctor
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
cp "$sdk/build/arm64/android-std.rtb" std.saved
printf 'invalid' >> "$sdk/build/arm64/android-std.rtb"
reject rattle doctor
grep -q 'does not match this SDK' log
reject rattle build apk
mv std.saved "$sdk/build/arm64/android-std.rtb"
printf 'invalid' >> "$sdk/sdk/android/host/app.o"
reject rattle doctor
grep -q 'host has changed' log
printf 'invalid' > "$sdk/sdk/android/ui.rti"
reject rattle check
reject install_kit "$archive"
grep -q 'modified installation' log
echo 'Passed: offline installation, templates, checks, signatures, device bridge and damaged artifacts'
