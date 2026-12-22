# SPDX-License-Identifier: Apache-2.0
"""Source snapshots for a standalone Android crate. The compiler resolves modules."""

import os
from pathlib import Path
import stat


EXTENSIONS = ('.rt', '.rs')


def directory(name, top):
    return not name.startswith('.') and not (top and name == 'build')


def walk(root):
    def failed(error):
        raise error

    # File-descriptor-relative opens keep symlink swaps out of the snapshot.
    for path, children, names, fd in os.fwalk(root, onerror=failed):
        children[:] = [d for d in children if directory(d, path == str(root))]
        yield Path(path), fd, names


class Sources:
    def __init__(self, folder):
        self.folder = folder
        self.folder.mkdir()
        self.files = {}

    def capture(self, root):
        """Update the private tree between requests, never during a compiler pass."""
        seen = set()
        for parent, fd, names in walk(root):
            sub = parent.relative_to(root)
            for name in names:
                if not name.endswith(EXTENSIONS):
                    continue
                relative = sub / name
                info = os.stat(name, dir_fd=fd, follow_symlinks=False)
                if not stat.S_ISREG(info.st_mode):
                    raise ValueError(f'expected a regular source file: {relative}')
                seen.add(relative)
                stamp = (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)
                if self.files.get(relative) == stamp:
                    continue
                target = self.folder / relative
                target.parent.mkdir(exist_ok=True, parents=True)
                source = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=fd)
                with os.fdopen(source, 'rb') as stream:
                    if not os.path.samestat(os.fstat(source), info):
                        raise ValueError(f'source replaced while reading: {relative}')
                    content = stream.read()
                    if os.fstat(source).st_ctime_ns != info.st_ctime_ns:
                        raise ValueError(f'source changed while reading: {relative}')
                self.files.pop(relative, None)
                target.write_bytes(content)
                self.files[relative] = stamp
        for relative in self.files.keys() - seen:
            (self.folder / relative).unlink()
            del self.files[relative]
        return self.folder / 'main.rt'
