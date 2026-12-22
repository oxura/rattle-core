# SPDX-License-Identifier: Apache-2.0
"""Single-generation native objects, serialized by the SDK's Android build lock."""

import hashlib
import os
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory


@contextmanager
def lock(directory, *, project=False):
    """Keep the SDK cache and each project's published APK single-writer."""
    if project and os.name != 'nt':
        fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    else:
        fd = os.open(directory / '.lock', os.O_RDWR | os.O_CREAT, 0o600)
    try:
        if os.name == 'nt':
            import errno
            import msvcrt
            import time
            # LK_LOCK gives up after ten seconds, even during a valid adb install.
            while True:
                try:
                    msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
                    break
                except OSError as error:
                    if error.errno != errno.EACCES:
                        raise
                    time.sleep(0.05)
        else:
            import fcntl
            fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        os.close(fd)


def digest(path):
    with path.open('rb') as data:
        return hashlib.file_digest(data, 'sha256').digest()


def identity(path):
    # stat follows symlinks in one syscall. Also key the invocation path:
    # some compiler drivers select their mode from argv[0].
    info = path.stat()
    return os.path.abspath(path), info.st_dev, info.st_ino, info.st_size, info.st_ctime_ns, info.st_mtime_ns


class Objects:
    def __init__(self, directory, scripts):
        self.directory = directory
        if directory is not None:
            directory.mkdir(mode=0o700, parents=True, exist_ok=True)
            self.seed = hashlib.sha256()
            for path in scripts:
                self.seed.update(digest(path))
            self.seed.update(os.fsencode(os.getenv('CCC_OVERRIDE_OPTIONS', '')))

    @contextmanager
    def compiling(self, output, *, tools, flags, inputs, companions=(), fingerprint=digest):
        """Restore all outputs together; a missing interface or layout invalidates the unit."""
        if self.directory is None:
            yield True
            return
        stamp = self.seed.copy()
        # Tools are trusted SDK inputs. Don't rehash a 130 MiB Clang for each .c file.
        identities = [identity(tool) for tool in tools]
        originals = [identity(path) for path in inputs]
        stamp.update(os.fsencode(repr((identities, list(map(str, flags))))))
        for path in inputs:
            stamp.update(os.fsencode(path.name) + b'\0')
            stamp.update(fingerprint(path))
        key = stamp.digest()
        outputs = (output, *companions)
        hit = all(self.restore(path, key) for path in outputs)
        yield not hit
        if identities != [identity(tool) for tool in tools] or originals != [identity(path) for path in inputs]:
            raise ValueError('build inputs changed during compilation; rebuild the project')
        if not hit:
            for path in outputs:
                self.store(path, key)

    def restore(self, output, key):
        slot = self.directory / (output.name + '.cache')
        if slot.is_symlink() or not slot.is_file():
            return False
        with slot.open('rb') as record:
            if record.read(32) != key:
                return False
            checksum = record.read(32)
            data = record.read()
        if not data or hashlib.sha256(data).digest() != checksum:
            return False
        output.write_bytes(data)
        return True

    def store(self, output, key):
        # The app's build directory can be on another filesystem. Replace a
        # complete record beside its destination, never a half-written stamp.
        slot = self.directory / (output.name + '.cache')
        data = output.read_bytes()
        with TemporaryDirectory(dir=self.directory) as folder:
            temp = Path(folder) / slot.name
            with temp.open('wb') as record:
                record.write(key)
                record.write(hashlib.sha256(data).digest())
                record.write(data)
            temp.replace(slot)
