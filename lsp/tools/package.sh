#!/usr/bin/env bash
# Run after setup.sh and dev.py build in a clean checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
source tools/inputs.sh
export LC_ALL=C
umask 022
verify "$sdk_sha" .toolchain/sdk.tar.gz
read -r _ version _ < <(./dev.py --version)
name=rattle-lsp-$version-linux-x86_64
mkdir -p ../dist
stage=$(mktemp -d ../dist/.package.XXXXXXXX)
trap 'rm -rf -- "$stage"' EXIT
pkg=$stage/$name
install -Dm755 build/rattle-lsp "$pkg/build/rattle-lsp"
install -m755 dev.py "$pkg/rattle-lsp"
install -m755 setup-proof.sh "$pkg/"
install -Dm644 tools/inputs.sh "$pkg/tools/inputs.sh"
install -m644 proof_host.py ../LICENSE ../NOTICE "$pkg/"

# Take the interfaces from the verified SDK, not an editable build tree.
# Keep layout data for constant evaluation and the original notice bundle.
mkdir -p "$pkg/.toolchain"
tar --no-same-owner -xzf .toolchain/sdk.tar.gz -C "$pkg/.toolchain" \
    rattle/lib/{core,os,access,heap,global,alloc,std}.{rti,rtc} rattle/notices
mv "$pkg/.toolchain/rattle/notices" "$pkg/notices"
tar --format=gnu --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner \
    --mode='u+rwX,go+rX,go-w' -C "$stage" -cf - "$name" | gzip -n -9 > "$stage/$name.tar.gz"
sum=$(sha256sum < "$stage/$name.tar.gz")
sed -e "s/@VERSION@/$version/g" -e "s/@SHA256@/${sum%% *}/g" tools/install.sh.in > "$stage/install.sh"
(cd "$stage" && sha256sum "$name.tar.gz" install.sh > SHA256SUMS)
mv "$stage/$name.tar.gz" "$stage/install.sh" "$stage/SHA256SUMS" ../dist/
cat ../dist/SHA256SUMS
