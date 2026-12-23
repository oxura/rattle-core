#!/usr/bin/env -S python3 -ISB
# SPDX-License-Identifier: Apache-2.0
"""Install the matching Android kit beside this installer or from its pinned release."""
import argparse
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import sysconfig
import tarfile
from tempfile import TemporaryDirectory
from zipfile import BadZipFile, ZipFile

# Replaced by package.sh. An unconfigured platform must never select a download.
version = ''
linux_sha256 = ''
windows_sha256 = ''
WINDOWS = os.name == 'nt'


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


@contextmanager
def locked(lib):
    # Serialize selection, including upgrades of a previously installed kit.
    if WINDOWS:
        import msvcrt
        with (lib / '.install.lock').open('a+b') as lock:
            msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
            yield
    else:
        import fcntl
        fd = os.open(lib, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            yield
        finally:
            os.close(fd)


def unpack(archive, stage):
    if WINDOWS:
        with ZipFile(archive) as package:
            package.extractall(stage)
    else:
        with tarfile.open(archive, 'r:gz') as package:
            for item in package:
                if not (item.isfile() or item.isdir()) or item.name.startswith('/') or '..' in Path(item.name).parts:
                    raise ValueError(f'unexpected archive member: {item.name}')
                # The entire archive is pinned. Keep executable bits on the CLI.
                package.extract(item, stage, **({'filter': 'data'} if hasattr(tarfile, 'data_filter') else {}))


def select(stage, kit, lib, command, build, setup):
    dest = lib / build
    selected = stage / 'selected'
    if WINDOWS:
        template = (kit / 'rattle.cmd').read_bytes()
        marker = b'%~dp0rattle'
        relative = fr'%~dp0..\lib\rattle\{build}\rattle'.encode('ascii')
        if os.path.lexists(command):
            old = re.escape(template).replace(re.escape(marker),
                rb'%~dp0\.\.\\lib\\rattle\\[0-9.]+(?:-rc\.[0-9]+)?-[a-f0-9]{16}\\rattle')
            if command.is_symlink() or not command.is_file() or not re.fullmatch(old, command.read_bytes()):
                raise ValueError(f'refusing to replace {command}')
        selected.write_bytes(template.replace(marker, relative))
    else:
        target = '../lib/rattle/current/rattle'
        if os.path.lexists(command) and (not command.is_symlink() or os.readlink(command) != target):
            raise ValueError(f'refusing to replace {command}')
        current = lib / 'current'
        if os.path.lexists(current) and (not current.is_symlink() or not re.fullmatch(
                r'[0-9.]+(?:-rc\.[0-9]+)?-[a-f0-9]{16}', os.readlink(current))):
            raise ValueError(f'refusing to replace {current}')
        selected.symlink_to(build)
    if os.path.lexists(dest):
        # Keep private build caches and the disposable signing key. Never
        # replace files in a running compiler version or accept changed inputs.
        if not dest.is_dir() or dest.is_symlink():
            raise ValueError(f'refusing to replace {dest}')
        for file in kit.rglob('*'):
            existing = dest / file.relative_to(kit)
            if existing.is_symlink() or (file.is_file() and (
                    not existing.is_file() or digest(existing) != digest(file))):
                raise ValueError(f'modified installation: {existing}')
    else:
        kit.rename(dest)
    cli = [sys.executable, '-ISB', dest / 'rattle']
    subprocess.run([*cli, 'new', 'probe', '--template', 'pulse'], cwd=stage, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([*cli, 'check'], cwd=stage / 'probe', check=True)
    if setup:
        # Do not switch an existing command until the new host passes.
        subprocess.run([*cli, 'doctor', '--install-android'], cwd=stage / 'probe', check=True)
    if WINDOWS:
        selected.replace(command)
    else:
        if not command.is_symlink():
            command.symlink_to(target)
        selected.replace(current)


def install():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', nargs='?', type=Path, help='local archive (never downloads when supplied)')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--offline', action='store_true', help='never download an archive or Android packages')
    mode.add_argument('--setup', action='store_true', help='check Java and install missing Android packages via sdkmanager')
    args = parser.parse_args()
    if sys.version_info < (3, 11) or sysconfig.get_platform() not in ('win-amd64', 'linux-x86_64'):
        parser.error('use 64-bit Python 3.11+ on Linux x86-64 or Windows x64')
    if WINDOWS:
        sys.stdout.reconfigure(encoding='utf-8')
        platform, suffix, expected = 'windows', '.zip', windows_sha256
        default = Path(os.environ['LOCALAPPDATA']) / 'Rattle'
    else:
        os.umask(0o077)
        platform, suffix, expected = 'linux', '.tar.gz', linux_sha256
        default = Path.home() / '.local'
        if 'avx2' not in Path('/proc/cpuinfo').read_text().split():
            parser.error('this Linux kit requires an AVX2 processor')
        subprocess.run(['bwrap', '--unshare-all', '--ro-bind', '/', '/', '--', '/bin/true'], check=True)
    if not re.fullmatch('[a-f0-9]{64}', expected):
        parser.error('use install-android.py from a release built for this platform')
    prefix = Path(os.getenv('RATTLE_PREFIX') or default)
    if not prefix.is_absolute():
        parser.error('RATTLE_PREFIX must be an absolute path')
    lib = prefix / 'lib/rattle'
    command = prefix / 'bin' / ('rattle.cmd' if WINDOWS else 'rattle')
    lib.mkdir(parents=True, exist_ok=True)
    command.parent.mkdir(exist_ok=True)
    name = f'rattle-android-sdk-{version}-{platform}-x86_64'
    filename = name + suffix
    source = args.archive or Path(__file__).resolve().with_name(filename)
    with TemporaryDirectory(dir=lib) as folder:
        stage = Path(folder)
        archive = stage / filename
        if args.archive or args.offline or source.exists():
            shutil.copyfile(source, archive)
        else:
            from urllib.request import urlopen
            url = f'https://github.com/oxura/rattle-core/releases/download/android-v{version}/{filename}'
            print(f'Downloading {url}')
            with urlopen(url, timeout=60) as response, archive.open('wb') as dst:
                shutil.copyfileobj(response, dst)
        if digest(archive) != expected:
            raise ValueError('Android SDK archive SHA-256 mismatch')
        unpack(archive, stage)
        with locked(lib):
            select(stage, stage / name, lib, command, f'{version}-{expected[:16]}', args.setup)
    print(f'Installed {command}\nAdd {command.parent} to PATH to run rattle from any directory.')
    if WINDOWS:
        print('Use trusted projects only. The Windows compiler runs without a sandbox.')


if __name__ == '__main__':
    try:
        install()
    except (OSError, ValueError, BadZipFile, tarfile.TarError, subprocess.CalledProcessError) as error:
        sys.exit(f'rattle: {error}')
