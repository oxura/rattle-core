# SPDX-License-Identifier: Apache-2.0
"""Source snapshots for a standalone Android crate. The compiler resolves modules."""

import hashlib
import os
from pathlib import Path
import stat


EXTENSIONS = ('.rt', '.rs')


def directory(name, top):
    # On Windows a pre-existing Build/ can be the staging directory itself.
    return not name.startswith('.') and not (top and os.path.normcase(name) == 'build')


def walk(root):
    def failed(error):
        raise error

    if os.name == 'nt':
        # Windows has no fwalk. Skip both directory symlinks and junctions,
        # including on Python 3.11 where Path.is_junction is unavailable.
        for path, children, names in os.walk(root, onerror=failed):
            parent = Path(path)
            children[:] = [d for d in children if directory(d, parent == root)
                           and not (parent / d).lstat().st_file_attributes & stat.FILE_ATTRIBUTE_REPARSE_POINT]
            yield parent, None, names
        return
    # File-descriptor-relative opens keep symlink swaps out of the snapshot.
    for path, children, names, fd in os.fwalk(root, onerror=failed):
        children[:] = [d for d in children if directory(d, path == str(root))]
        yield Path(path), fd, names


class Sources:
    def __init__(self, folder):
        self.folder = folder
        self.folder.mkdir()
        self.files = {}

    def snapshot(self):
        # Exact file names (including case) and contents, independent of walk
        # order. A sibling that changes module lookup changes the key too.
        return frozenset(identity for _, identity in self.files.values())

    def capture(self, root):
        """Update the private tree between requests, never during a compiler pass."""
        seen = set()
        for parent, fd, names in walk(root):
            sub = parent.relative_to(root)
            for name in names:
                if not os.path.normcase(name).endswith(EXTENSIONS):
                    continue
                relative = sub / name
                path = parent / name if fd is None else name
                info = os.stat(path, dir_fd=fd, follow_symlinks=False)
                if not stat.S_ISREG(info.st_mode):
                    raise ValueError(f'expected a regular source file: {relative}')
                seen.add(relative)
                stamp = (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)
                # Windows ctime is creation time. A same-size edit can restore
                # mtime, so don't reuse a snapshot based on those fields.
                if fd is not None and relative in self.files and self.files[relative][0] == stamp:
                    continue
                target = self.folder / relative
                target.parent.mkdir(exist_ok=True, parents=True)
                flags = os.O_BINARY if fd is None else os.O_NOFOLLOW | os.O_NONBLOCK
                source = os.open(path, os.O_RDONLY | flags, dir_fd=fd)
                with os.fdopen(source, 'rb') as stream:
                    opened = os.fstat(source)
                    if not os.path.samestat(opened, info):
                        raise ValueError(f'source replaced while reading: {relative}')
                    content = stream.read()
                    after = os.fstat(source)
                    # Windows stat(path) may report creation time for ctime
                    # while fstat reports change time. Compare like with like.
                    ctime = opened.st_ctime_ns if fd is None else info.st_ctime_ns
                    if (after.st_size != info.st_size or after.st_mtime_ns != info.st_mtime_ns
                            or after.st_ctime_ns != ctime or len(content) != after.st_size):
                        raise ValueError(f'source changed while reading: {relative}')
                    if fd is None and not os.path.samestat(after, path.lstat()):
                        raise ValueError(f'source replaced while reading: {relative}')
                self.files.pop(relative, None)
                target.write_bytes(content)
                self.files[relative] = stamp, (str(relative), hashlib.sha256(content).digest())
        for relative in self.files.keys() - seen:
            (self.folder / relative).unlink()
            del self.files[relative]
        return self.folder / 'main.rt'
