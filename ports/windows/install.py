# SPDX-License-Identifier: Apache-2.0
"""Install a pinned Android SDK ZIP for this Windows user, without network access."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import sysconfig
from tempfile import TemporaryDirectory
from zipfile import BadZipFile, ZipFile

# Filled in by the release packager.
version = ''
sha256 = ''


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def install():
    name = f'rattle-android-sdk-{version}-windows-x86_64'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', nargs='?', type=Path, default=Path(__file__).with_name(name + '.zip'))
    args = parser.parse_args()
    if not re.fullmatch('[a-f0-9]{64}', sha256):
        parser.error('use install-android.py from a release')
    if sys.version_info < (3, 11) or sysconfig.get_platform() != 'win-amd64':
        parser.error('use 64-bit Python 3.11 or newer on Windows x64')
    sys.stdout.reconfigure(encoding='utf-8')
    prefix = Path(os.getenv('RATTLE_PREFIX') or Path(os.environ['LOCALAPPDATA']) / 'Rattle')
    if not prefix.is_absolute():
        parser.error('RATTLE_PREFIX must be an absolute path')
    lib = prefix / 'lib/rattle'
    command = prefix / 'bin/rattle.cmd'
    build = f'{version}-{sha256[:16]}'
    dest = lib / build
    lib.mkdir(parents=True, exist_ok=True)
    command.parent.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=lib) as folder:
        stage = Path(folder)
        archive = stage / 'sdk.zip'
        shutil.copyfile(args.archive, archive)
        if digest(archive) != sha256:
            raise ValueError('Android SDK archive SHA-256 mismatch')
        with ZipFile(archive) as package:
            package.extractall(stage)
        kit = stage / name
        # Install a relocatable launcher without symlinks or administrator rights.
        template = (kit / 'rattle.cmd').read_bytes()
        marker = b'%~dp0rattle'
        relative = fr'%~dp0..\lib\rattle\{build}\rattle'.encode('ascii')
        if os.path.lexists(command):
            old = re.escape(template).replace(re.escape(marker),
                rb'%~dp0\.\.\\lib\\rattle\\[0-9.]+(?:-rc\.[0-9]+)?-[a-f0-9]{16}\\rattle')
            if command.is_symlink() or not command.is_file() or not re.fullmatch(old, command.read_bytes()):
                raise ValueError(f'refusing to replace {command}')
        if os.path.lexists(dest):
            # Preserve the local debug key and caches, not modified SDK inputs.
            if not dest.is_dir() or dest.is_symlink():
                raise ValueError(f'refusing to replace {dest}')
            for file in kit.rglob('*'):
                if file.is_file():
                    current = dest / file.relative_to(kit)
                    if current.is_symlink() or not current.is_file() or digest(current) != digest(file):
                        raise ValueError(f'modified installation: {current}')
        else:
            kit.rename(dest)
        cli = [sys.executable, '-ISB', dest / 'rattle']
        subprocess.run([*cli, 'new', 'probe', '--template', 'studio'], cwd=stage, check=True, stdout=subprocess.DEVNULL)
        subprocess.run([*cli, 'check'], cwd=stage / 'probe', check=True)
        selected = stage / 'rattle.cmd'
        selected.write_bytes(template.replace(marker, relative))
        selected.replace(command)
    print(f'Installed {command}\nNext: add {command.parent} to PATH and run rattle doctor')
    print('Use trusted projects only. The Windows compiler runs without a sandbox.')


if __name__ == '__main__':
    try:
        install()
    except (OSError, ValueError, BadZipFile, subprocess.CalledProcessError) as error:
        sys.exit(f'rattle: {error}')
