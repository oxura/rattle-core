# SPDX-License-Identifier: Apache-2.0
"""Cross-package the shared Android SDK with its Windows-native tools."""
from pathlib import Path
import shutil
import sys
import zipfile

root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / 'ports/android'))
import apk

# The API, MIR and target objects are portable; the tool identities are not.
sdk = root / 'sdk/android'
linker = apk.arm64.OUT / 'arm64-link.exe'
(sdk / 'ui.sha256').write_text(apk.arm64.dev.android_ui_digest(linker) + '\n')
for backend in ('gpu', 'vulkan'):
    obj = sdk / (backend + '.o')
    obj.with_suffix('.sha256').write_text(apk.runtime_digest(obj, linker) + '\n')

with zipfile.ZipFile(root.parent / (root.name + '.zip'), 'w') as out:
    for path in sorted(root.rglob('*')):
        if path.is_dir():
            continue
        if path.is_symlink() or not path.is_file():
            raise ValueError(f'not a regular SDK input: {path}')
        entry = zipfile.ZipInfo(path.relative_to(root.parent).as_posix())
        entry.compress_type = zipfile.ZIP_DEFLATED
        entry.external_attr = 0o100644 << 16
        with path.open('rb') as src, out.open(entry, 'w') as dst:
            shutil.copyfileobj(src, dst)
