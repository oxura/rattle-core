# SPDX-License-Identifier: Apache-2.0
"""Foreground Android build sessions. Only --hot uses the private device channel."""
from contextlib import ExitStack, closing, nullcontext
import ctypes
import os
from pathlib import Path
import secrets
import shlex
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

import apk
import incremental


class Compiler:
    """Own one sandbox and one compiler for a fixed graph of SDK inputs."""
    def __init__(self):
        self.temp = TemporaryDirectory(prefix='rattle-front-')
        self.work = Path(self.temp.name) / 'model'
        self.work.mkdir()
        # Do not expose platform objects to the frontend's writable mount.
        self.platform = Path(self.temp.name) / 'platform'
        self.platform.mkdir()
        self.host = None
        self.target = None
        self.process = None
        self.sdk = {}

    def close(self):
        self.stop()
        self.temp.cleanup()

    def stop(self):
        if self.process:
            with self.process as child:
                child.stdin.close()
            self.process = None

    def sdk_digest(self, path):
        stamp = incremental.identity(path)
        if path not in self.sdk or self.sdk[path][0] != stamp:
            self.sdk[path] = (stamp, incremental.digest(path))
        return self.sdk[path][1]

    def request(self, command):
        self.process.stdin.write(command)
        self.process.stdin.flush()
        answer = self.process.stdout.readline()
        if answer == b'failed\n':
            raise ValueError('compilation failed')
        if answer != b'ok\n':
            raise RuntimeError('compiler session terminated; rebuild the ARM64 tools and restart')
        if command != b'I' and os.getenv('RATTLE_BUILD_STATS'):
            name = 'front.stats' if command == b'F' else 'codegen.stats'
            print((self.work / name).read_text().strip(), file=sys.stderr, flush=True)

    def frontend(self, dev, workspace, out, source, folder, flags, bodies):
        tool = out / 'arm64-link'
        sdk = dev.SDK / 'lib'
        # The bind mount keeps its inode across saves, including editor renames.
        main = self.work / 'input.rt'
        shutil.copyfile(source, main)
        if not self.process:
            for path in folder.iterdir():
                if path.suffix in ('.rtb', '.rtc', '.rti'):
                    shutil.copyfile(path, self.work / path.name)
            command = [*dev.SANDBOX, '--ro-bind', workspace, '/src', '--ro-bind', sdk, '/sdk/lib',
                       '--ro-bind', out / 'listings.rt', '/listings.rt', '--bind', self.work, '/work',
                       '--ro-bind', main, '/standalone.rt', '--ro-bind', tool, '/link', '--chdir', '/work',
                       '/link', 'android-session', *bodies, 'bodies', *flags, '--output', 'app.rtb', '/standalone.rt']
            self.process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.request(b'F')
        for name in ('app.rtb', 'app.rti', 'app.rtc'):
            shutil.copyfile(self.work / name, folder / name)

    def link(self, folder, llvm):
        shutil.copyfile(folder / 'android_entry.rtb', self.work / 'android_entry.rtb')
        self.request(b'I' if llvm else b'L')
        shutil.copyfile(self.work / 'program', folder / 'program')


class Hot:
    def __init__(self):
        self.channel = 'rt-' + secrets.token_hex(12) + '-'
        self.device = None
        self.target = None

    def send(self, library):
        adb, package, _ = self.device
        name = self.channel + secrets.token_hex(8) + '.so'
        # Hold the return FIFO open before publishing. A crashed or replaced
        # app cannot acknowledge a module from a different foreground session.
        script = f'''set -e
cd files
umask 077
p={name}
trap 'rm -f "$p" "$p.tmp" "$p.ack"' EXIT
mkfifo "$p.ack"
exec 3<>"$p.ack"
cat >"$p.tmp"
chmod 400 "$p.tmp"
mv "$p.tmp" "$p"
read -r -t 8 result <&3
printf '%s\\n' "$result"'''
        command = shlex.join(['run-as', package, 'sh', '-c', script])
        if os.getenv('RATTLE_BUILD_STATS'):
            print(f'update {library.stat().st_size} bytes', file=sys.stderr)
        with library.open('rb') as stream:
            result = subprocess.run([*adb, 'shell', '-T', command], stdin=stream, stdout=subprocess.PIPE,
                                    text=True, timeout=12)
        if result.returncode or not result.stdout.strip():
            raise ValueError('hot reload outcome unknown: no device acknowledgement')
        if result.stdout.strip() != 'ok':
            raise ValueError('hot reload rejected: ' + result.stdout.strip())


def changes(images):
    libc = ctypes.CDLL(None, use_errno=True)
    fd = libc.inotify_init1(os.O_CLOEXEC)
    if fd < 0:
        raise OSError(ctypes.get_errno(), 'cannot start inotify')
    with os.fdopen(fd, 'rb', buffering=0) as events:
        def subscribe(path):
            # Close after write, atomic replacement, removal, watched directory moved/deleted.
            wd = libc.inotify_add_watch(fd, os.fsencode(path), 0x8 | 0xc0 | 0x200 | 0xc00)
            if wd < 0:
                raise OSError(ctypes.get_errno(), 'cannot watch directory', path)
            return wd

        root = subscribe('.')
        if images:
            subscribe(images)
        yield False
        while True:
            batch = events.read(65536)
            pos = 0
            dirty = False
            resources = False
            while pos < len(batch):
                wd, mask, _, size = struct.unpack_from('iIII', batch, pos)
                pos += 16
                name = batch[pos:pos + size].rstrip(b'\0')
                pos += size
                if mask & (0xc00 | 0x8000):
                    raise ValueError('watched directory was removed or moved')
                if wd != root or name == b'rattle.toml':
                    resources = True
                elif name == b'main.rt':
                    dirty = True
            if dirty or resources:
                yield resources


def platform_key(translator):
    port = apk.PORT
    ui = apk.ROOT / 'sdk/ui'
    paths = [*port.glob('*.c'), *port.glob('*.h'), *(port / 'src').rglob('*.rt'),
             ui / 'BUILD.bazel', *(ui / 'src').rglob('*.rt'), apk.arm64.OUT / 'arm64-link',
             apk.arm64.OUT / 'listings.rt', apk.arm64.dev.SDK / 'bin/rattle', apk.NDK / 'clang',
             *(apk.arm64.dev.SDK / 'lib').glob('*.rt?')]
    if translator:
        paths.append(translator)
    return sorted(incremental.identity(path) for path in paths)


def run(args, android):
    hot = Hot() if args.hot else None
    compiler = nullcontext() if args.no_cache else closing(Compiler())
    with compiler as session, ExitStack() as signing:
        signer = signing.enter_context(apk.debug_session(not args.no_cache, watch=not args.hot))
        for resources in changes(args.images):
            if resources and hot and hot.device:
                raise ValueError('manifest or assets changed; restart --hot to rebuild the APK')
            started = time.monotonic_ns()
            updating = hot and hot.device
            try:
                android(args, None, signer, session, hot)
                if hot and not updating:
                    # Only the installed APK needs a signature. Don't keep
                    # a JVM or an open keystore session for model updates.
                    signing.close()
                    signer = None
                if updating:
                    elapsed = (time.monotonic_ns() - started) / 1e6
                    print(f'Hot reload accepted in {elapsed:.1f} ms', flush=True)
            except BrokenPipeError:
                raise RuntimeError('Android build worker stopped') from None
            except (ValueError, OSError, subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
                print(f'rattle: {error}', file=sys.stderr)
            print('Watching for changes', flush=True)
