# SPDX-License-Identifier: Apache-2.0
"""Single-generation native objects, serialized by the SDK's Android build lock."""

import hashlib
import os
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory


def digest(path):
    with path.open('rb') as data:
        return hashlib.file_digest(data, 'sha256').digest()


def identity(path):
    path = path.resolve(strict=True)
    info = path.stat()
    return str(path), info.st_dev, info.st_ino, info.st_size, info.st_ctime_ns, info.st_mtime_ns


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
    def compiling(self, output, *, tools, flags, inputs):
        """Restore one checked object, or publish only after a successful compile."""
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
            stamp.update(digest(path))
        key = stamp.digest()
        slot = self.directory / (output.name + '.cache')
        hit = False
        if slot.is_file() and not slot.is_symlink():
            with slot.open('rb') as record:
                if record.read(32) == key:
                    checksum = record.read(32)
                    data = record.read()
                    if data and hashlib.sha256(data).digest() == checksum:
                        output.write_bytes(data)
                        hit = True
        yield not hit
        if identities != [identity(tool) for tool in tools] or originals != [identity(path) for path in inputs]:
            raise ValueError('build inputs changed during compilation; rebuild the project')
        if hit:
            return
        # The app's build directory can be on another filesystem. Replace a
        # complete record beside its destination, never a half-written stamp.
        data = output.read_bytes()
        with TemporaryDirectory(dir=self.directory) as folder:
            temp = Path(folder) / slot.name
            with temp.open('wb') as record:
                record.write(key)
                record.write(hashlib.sha256(data).digest())
                record.write(data)
            temp.replace(slot)
