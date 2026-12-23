# SPDX-License-Identifier: Apache-2.0
"""Foreground Android build sessions. Only --hot uses the private device channel."""
import base64
from contextlib import ExitStack, closing, nullcontext
import ctypes
import io
import os
from pathlib import Path
import secrets
import select
import shlex
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import zlib

import apk
import app_files
import incremental


class Compiler:
    """Own one workspace and one compiler for a fixed graph of SDK inputs."""
    def __init__(self):
        self.temp = TemporaryDirectory(prefix='rattle-front-')
        self.sources = app_files.Sources(Path(self.temp.name) / 'app')
        self.work = Path(self.temp.name) / 'model'
        self.work.mkdir()
        # Do not expose platform objects to the frontend's writable mount.
        self.platform = Path(self.temp.name) / 'platform'
        self.platform.mkdir()
        self.host = None
        self.layout = None
        self.archive = None
        self.alignment = None
        self.ui = None
        self.objects = {}
        self.entry = None
        self.target = None
        self.process = None
        self.translator = None
        self.sdk = {}
        self.models = {}

    def remember(self, snapshot, obj):
        # Only successful direct emissions in this fixed SDK/ABI session.
        # Four slots cover save, undo and redo without retaining any ASTs.
        if obj.stat().st_size > 2 << 20:
            return obj
        if len(self.models) == 4:
            path = self.models.pop(next(iter(self.models)))
        else:
            path = self.work / f'accepted-{len(self.models)}.o'
        obj.replace(path)
        self.models[snapshot] = path
        return path

    def close(self):
        self.stop()
        self.temp.cleanup()

    def stop(self):
        if self.translator:
            with self.translator as child:
                child.stdin.close()
            self.translator = None
        if self.process:
            with self.process as child:
                child.stdin.close()
            self.process = None

    def translate(self, command):
        # stdout is a one-line protocol. Diagnostics go straight to the CLI
        # so a failed large translation never blocks on an unread error pipe.
        if not self.translator:
            self.translator = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        child = self.translator
        try:
            child.stdin.write(b'I')
            child.stdin.flush()
            if not select.select([child.stdout], [], [], 60)[0]:
                raise ValueError('LLVM translation timed out')
            if child.stdout.readline() != b'ok\n':
                raise ValueError('LLVM translation failed; use the translator built with the current llvm.patch')
        except (OSError, ValueError):
            # Discard the pipe and any late reply before accepting another edit.
            self.translator = None
            with child:
                child.kill()
            raise

    def entry_key(self):
        return tuple(incremental.digest(self.work / name) for name in ('app.rti', 'app.rtc'))

    def cache(self, directory, scripts):
        if directory not in self.objects:
            self.objects[directory] = incremental.Objects(directory, scripts)
        return self.objects[directory]

    def sdk_digest(self, path):
        stamp = incremental.identity(path)
        if path not in self.sdk or self.sdk[path][0] != stamp:
            self.sdk[path] = (stamp, incremental.digest(path))
        return self.sdk[path][1]

    def request(self, command):
        self.process.stdin.write(command)
        self.process.stdin.flush()
        answer = self.process.stdout.readline()
        if answer in (b'failed\n', b'failed\r\n'):
            raise ValueError('compilation failed')
        if answer not in (b'ok\n', b'ok\r\n'):
            raise RuntimeError('compiler session terminated; rebuild the ARM64 tools and restart')
        if command != b'I' and os.getenv('RATTLE_BUILD_STATS'):
            name = 'front.stats' if command == b'F' else 'codegen.stats'
            print((self.work / name).read_text().strip(), file=sys.stderr, flush=True)

    def frontend(self, link, flags, bodies):
        if not self.process:
            command = [*link, 'android-session', *bodies, 'bodies', *flags, '--output', 'app.rtb', '/app/main.rt']
            self.process = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.request(b'F')

    def link(self, llvm, hot):
        self.request(b'I' if llvm else b'H' if hot else b'L')


# The reference is always the last *acknowledged* ELF, never the last build.
# Bound CPU and memory for unusually large programs; they use the streaming path.
DELTA_LIMIT = 4 << 20
# A complete inline header still fits a single atomic Linux pipe write.
INLINE_LIMIT = 768
OCTAL = tuple(f'\\0{n:03o}'.encode() for n in range(256))


def delta(base, image):
    # Zero-extend or truncate the old image. XOR keeps equal bytes zero even
    # at discontiguous offsets (relocations, build ID and code can all change).
    mask = int.from_bytes(base[:len(image)], 'little') ^ int.from_bytes(image, 'little')
    return b'RTD1' + struct.pack('<II', len(image), zlib.crc32(base)) + zlib.compress(
        mask.to_bytes(len(image), 'little'), 1)


class Hot:
    def __init__(self):
        self.channel = 'rt-' + secrets.token_hex(12) + '-'
        self.accepted = None
        self.device = None
        self.target = None
        self.transport = None

    def open(self):
        adb, package, _ = self.device
        # adb.exe can interpret Ctrl-Z as EOF even with `shell -T`. Only
        # Windows transports encoded bytes; the loader always verifies the
        # original decoded size and ownership before loading the module.
        receive = ('head -c "$(((size + 2) / 3 * 4))" | base64 -d' if apk.WINDOWS else 'head -c "$size"')
        # One shell and reply FIFO per connection. Each generation gets a
        # fresh inode, created read-only before streaming through its open
        # descriptor. Android checks the announced length before dlopen.
        script = f'''set -e
cd files
umask 077
id={self.channel}{secrets.token_hex(8)}
trap 'rm -f "$id.ack"; if test -n "$p"; then rm -f "$p"; fi' EXIT
mkfifo "$id.ack"
exec 3<>"$id.ack"
umask 377
set -C
while read -r nonce size crc inline; do
    p=$id-$nonce-$size-$crc.wire.so
    if test -n "$inline"; then
        print -n -- "$inline" >"$p"
    else
        {receive} >"$p"
    fi
    read -r -t 8 result <&3
    print -r -- "$result"
done'''
        command = shlex.join(['run-as', package, 'sh', '-c', script])
        # Ctrl-C belongs to the watcher. Let close() deliver EOF so the
        # device shell can remove its FIFO before adb disconnects.
        options = ({'creationflags': subprocess.CREATE_NEW_PROCESS_GROUP} if apk.WINDOWS
                   else {'bufsize': 0, 'start_new_session': True})
        self.transport = subprocess.Popen([*adb, 'shell', '-T', command], stdin=subprocess.PIPE,
                                          stdout=subprocess.PIPE, **options)
        if not apk.WINDOWS:
            os.set_blocking(self.transport.stdin.fileno(), False)

    def close(self):
        if self.transport:
            with self.transport as process:
                self.transport = None
                process.stdin.close()
                try:
                    process.wait(timeout=1)
                except subprocess.TimeoutExpired:
                    process.kill()

    def windows_transfer(self, stream, header):
        # Windows select() accepts sockets, not anonymous pipes. Closing adb
        # unblocks both a backpressured write and a missing acknowledgement.
        from concurrent.futures import ThreadPoolExecutor
        child = self.transport

        def exchange():
            child.stdin.write(header)
            # A multiple of three keeps padding on the final block only.
            while block := stream.read(48 * 1024):
                child.stdin.write(base64.b64encode(block))
            child.stdin.flush()
            return child.stdout.readline(257)

        with ThreadPoolExecutor(max_workers=1) as worker:
            reply = worker.submit(exchange)
            try:
                return reply.result(timeout=12)
            except TimeoutError:
                return None
            finally:
                if not reply.done():
                    child.kill()

    def splice(self, stream, header, size):
        pipe = self.transport.stdin.fileno()
        reply = self.transport.stdout.fileno()
        deadline = time.monotonic() + 12
        if os.write(pipe, header) != len(header):
            return None
        # Splice from the staging file without materializing a second DSO
        # in Python. Bound backpressure as well as the acknowledgement.
        while size:
            if not select.select([], [pipe], [], max(0, deadline - time.monotonic()))[1]:
                return None
            if isinstance(stream, io.BytesIO):
                n = os.write(pipe, stream.getbuffer()[-size:])
            else:
                n = os.sendfile(pipe, stream.fileno(), None, size)
            if not n:
                return None
            size -= n
        ack = bytearray()
        while not ack.endswith(b'\n'):
            if not select.select([reply], [], [], max(0, deadline - time.monotonic()))[0]:
                return None
            part = os.read(reply, 256)
            if not part or len(ack) + len(part) > 256:
                return None
            ack.extend(part)
        return ack

    def transfer(self, stream, size, checksum):
        if not self.transport:
            self.open()
        nonce = secrets.token_hex(8).encode()
        header = nonce + f' {size} {checksum}'.encode()
        # Android mksh can emit small binary deltas without launching head,
        # mv or base64. Never interpolate app bytes into a shell command.
        if isinstance(stream, io.BytesIO) and 0 < size <= INLINE_LIMIT:
            header += b' ' + b''.join(map(OCTAL.__getitem__, stream.read(size)))
            size = 0
        header += b'\n'
        ack = self.windows_transfer(stream, header) if apk.WINDOWS else self.splice(stream, header, size)
        if not ack or len(ack) > 256 or not ack.endswith(b'\n'):
            return None
        token, _, result = ack.rstrip().partition(b' ')
        if token == nonce:
            return result.decode('ascii')

    def send(self, library):
        with library.open('rb') as stream:
            size = os.fstat(stream.fileno()).st_size
            if not 0 < size <= 64 * 1024 * 1024:
                raise ValueError('invalid hot module size')
            image = stream.read() if size <= DELTA_LIMIT else None
            if image is None:
                crc = 0
                while block := stream.read(65536):
                    crc = zlib.crc32(block, crc)
            else:
                crc = zlib.crc32(image)
            patch = delta(self.accepted, image) if image and self.accepted else None
            self.accepted = None  # a missing acknowledgement invalidates both bases
            try:
                wire = len(patch) if patch and len(patch) < size else size
                if wire < size:
                    result = self.transfer(io.BytesIO(patch), wire, crc)
                if wire == size or result == 'base mismatch':
                    stream.seek(0)
                    result = self.transfer(stream, size, crc)
                    wire = size
                if os.getenv('RATTLE_BUILD_STATS'):
                    print(f'update {size} bytes, wire {wire} bytes', file=sys.stderr)
            except OSError as error:
                self.close()
                raise ValueError('hot reload outcome unknown: device channel interrupted') from error
        if not result:
            self.close()
            raise ValueError('hot reload outcome unknown: no device acknowledgement')
        if result == 'ok data':
            if os.getenv('RATTLE_BUILD_STATS'):
                print('reused loaded code', file=sys.stderr)
        elif result != 'ok':
            raise ValueError('hot reload rejected: ' + result)
        self.accepted = image


def windows_changes(images):
    """Wake on native directory notifications, including atomic editor saves."""
    from ctypes import wintypes as win
    kernel = ctypes.WinDLL('kernel32', use_last_error=True)
    first = kernel.FindFirstChangeNotificationW
    first.argtypes = (win.LPCWSTR, win.BOOL, win.DWORD)
    first.restype = win.HANDLE
    next_change = kernel.FindNextChangeNotification
    close = kernel.FindCloseChangeNotification
    next_change.argtypes = close.argtypes = (win.HANDLE,)
    wait = kernel.WaitForMultipleObjects
    wait.argtypes = (win.DWORD, ctypes.POINTER(win.HANDLE), win.BOOL, win.DWORD)
    wait.restype = win.DWORD

    def fingerprint(path):
        try:
            if not path.is_symlink() and path.is_file():
                return incremental.digest(path)
        except FileNotFoundError:
            pass  # Renamed during the snapshot; notifications are already armed.

    def sources():
        # The root subscription also sees build/. Compare only source bytes
        # and names, not timestamps: editors may preserve the last write time.
        return {str(parent / name): fingerprint(parent / name)
                for parent, _, names in app_files.walk(Path('.'))
                for name in names if os.path.normcase(name).endswith(app_files.EXTENSIONS)}

    with ExitStack() as stack:
        def subscribe(path, recursive):
            # File names, directory names, sizes and last writes.
            handle = first(str(path), recursive, 0x01 | 0x02 | 0x08 | 0x10)
            if handle == win.HANDLE(-1).value:
                raise ctypes.WinError(ctypes.get_last_error())
            stack.callback(close, handle)
            return handle

        watches = [subscribe(Path.cwd(), True)]
        if images:
            watches.append(subscribe(images.resolve(), False))
        handles = (win.HANDLE * len(watches))(*watches)
        config = Path('rattle.toml')
        state, manifest = sources(), fingerprint(config)
        yield False
        while True:
            # A bounded wait lets Python deliver Ctrl-C without polling files.
            index = wait(len(handles), handles, False, 250)
            if index == 258:  # WAIT_TIMEOUT
                continue
            if index >= len(handles) or not next_change(handles[index]):
                raise ctypes.WinError(ctypes.get_last_error())
            if index == 1:
                yield True
                continue
            current, settings = sources(), fingerprint(config)
            if current != state or settings != manifest:
                resources = settings != manifest
                state, manifest = current, settings
                yield resources


def changes(images):
    if apk.WINDOWS:
        yield from windows_changes(images)
        return
    libc = ctypes.CDLL(None, use_errno=True)
    fd = libc.inotify_init1(os.O_CLOEXEC)
    if fd < 0:
        raise OSError(ctypes.get_errno(), 'cannot start inotify')
    with os.fdopen(fd, 'rb', buffering=0) as events:
        def subscribe(path):
            # Close after write, atomic replacement, creation and removal.
            wd = libc.inotify_add_watch(fd, os.fsencode(path), 0x8 | 0xc0 | 0x100 | 0x200 | 0xc00)
            if wd < 0:
                raise OSError(ctypes.get_errno(), 'cannot watch directory', path)
            return wd

        root = subscribe('.')
        assets = subscribe(images) if images else None

        def tree():
            return {subscribe(path) for path, _, _ in app_files.walk(Path('.'))}

        watched = tree()
        yield False
        while True:
            batch = events.read(65536)
            pos = 0
            dirty = resources = topology = False
            while pos < len(batch):
                wd, mask, _, size = struct.unpack_from('iIII', batch, pos)
                pos += 16
                name = batch[pos:pos + size].rstrip(b'\0')
                pos += size
                if mask & 0x4000:
                    raise ValueError('inotify queue overflow; restart the watch session')
                if mask & (0xc00 | 0x8000):
                    if wd in (root, assets):
                        raise ValueError('watched directory was removed or moved')
                    topology |= wd in watched
                elif mask & 0x40000000:
                    topology |= wd in watched and app_files.directory(os.fsdecode(name), wd == root)
                elif not mask & 0x100:
                    if wd == assets or wd == root and name == b'rattle.toml':
                        resources = True
                    elif wd in watched and os.fsdecode(name).endswith(app_files.EXTENSIONS):
                        dirty = True
            if topology:
                current = tree()
                for wd in watched - current:
                    if wd != assets:
                        libc.inotify_rm_watch(fd, wd)
                watched = current
            if topology or dirty or resources:
                yield resources


def platform_key(translator):
    port = apk.PORT
    ui = apk.ROOT / 'sdk/ui'
    paths = [port / 'apk.py', port / 'incremental.py', Path(apk.arm64.__file__),
             port / 'NativeManifest.xml', apk.ROOT / 'LICENSE', apk.ROOT / 'NOTICE',
             apk.ZIPALIGN, apk.AAPT2, apk.ANDROID, apk.APKSIGNER,
             *(p for p in (port / 'res').rglob('*') if p.is_file()),
             *port.glob('*.c'), *port.glob('*.h'), *(port / 'src').rglob('*.rt'), *apk.BRIDGE,
             ui / 'BUILD.bazel', *(ui / 'src').rglob('*.rt'), apk.arm64.LINKER,
             apk.arm64.OUT / 'listings.rt', apk.arm64.dev.ANDROID_STD,
             *(apk.arm64.dev.SDK / 'lib').glob('*.rt?')]
    if apk.PACKAGED:
        paths.extend([apk.KIT_LD, apk.HOST_STAMP, *apk.host_files()])
    else:
        paths.append(apk.NDK_ROOT / 'sources/android/native_app_glue/NOTICE')
        if (port / 'res/raw').is_dir() and apk.GLSLC.is_file():
            paths.append(apk.GLSLC)
    if not apk.PACKAGED or apk.CLANG.exists():
        paths.extend([apk.CLANG, apk.LD])
    if translator:
        paths.append(translator)
    return sorted(incremental.identity(path) for path in paths)


def run(args, android):
    hot = Hot() if args.hot else None
    compiler = nullcontext() if args.no_cache else closing(Compiler())
    with compiler as session, closing(hot) if hot else nullcontext(), ExitStack() as signing:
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
            except subprocess.CalledProcessError as error:
                print(f'rattle: {Path(error.cmd[0]).name} failed (exit {error.returncode})', file=sys.stderr)
            except (ValueError, OSError, subprocess.TimeoutExpired) as error:
                print(f'rattle: {error}', file=sys.stderr)
            print('Watching for changes', flush=True)
