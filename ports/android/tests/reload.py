# SPDX-License-Identifier: Apache-2.0
"""Exercise run android --hot on the disposable API 30 AVD used by native.py."""
import argparse
import fcntl
import io
import sys
import os
from pathlib import Path
import re
import secrets
import select
import signal
import struct
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('serial')
parser.add_argument('--llvm', type=Path)
parser.add_argument('--rattle', type=Path, help='test an installed SDK including its own host and linker')
args = parser.parse_args()
if not re.fullmatch(r'emulator-\d+', args.serial):
    parser.error('use a disposable emulator')
adb = ['adb', '-s', args.serial]
port = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(port))
import watch
cli = args.rattle.resolve() if args.rattle else port.parents[1] / 'rattle'
name = 'reload' + secrets.token_hex(5)
package = f'com.example.{name}.debug.hot'


def shell(cmd):
    return subprocess.check_output([*adb, 'shell', cmd], text=True, timeout=15).strip()


def screen(middle, end):
    shell('uiautomator dump /dev/tty >/dev/null')
    raw = subprocess.check_output([*adb, 'exec-out', 'screencap'], timeout=10)
    if struct.unpack_from('<III', raw) != (750, 1500, 1) or len(raw) != 16 + 750*1500*4:
        raise AssertionError('expected 750x1500 RGBA8888 portrait')
    pixels = memoryview(raw)[16:]
    for x, filled in [(100, True), (400, middle), (560, end), (660, False)]:
        i = (364*750 + x)*4
        if pixels[i:i+3] != bytes.fromhex('006953' if filled else 'dbe5e3'):
            raise AssertionError(f'unexpected slider at {x}: {pixels[i:i+3].hex()}')
    return pixels[180*750*4:390*750*4], pixels[423*750*4:526*750*4]


def response(expected):
    log = bytearray()
    while b'Watching for changes' not in log:
        if not select.select([watcher.stdout], [], [], 60)[0]:
            raise TimeoutError(log.decode())
        chunk = os.read(watcher.stdout.fileno(), 16384)
        if not chunk:
            raise AssertionError(log.decode())
        log.extend(chunk)
    if expected.encode() not in log:
        raise AssertionError(log.decode())
    print(log.decode().split('Watching')[0].strip().splitlines()[-1])
    return log.decode()


def change(code, expected='Hot reload accepted', *, file=None):
    target = file or source
    tmp = target.with_suffix('.tmp')
    tmp.write_text(code)
    tmp.replace(target)
    reply = response(expected)
    if apk.read_bytes() != installed or shell(f'pidof {package}') != pid:
        raise AssertionError('replaced the APK or restarted Android')
    return reply


with TemporaryDirectory() as tmp:
    project = Path(tmp) / name
    subprocess.run([cli, 'new', project], check=True)
    source = project / 'main.rt'
    original = (port / 'bench/level.rt').read_text()
    (project / 'logic.rt').write_text('pub mod slider;\n')
    slider = project / 'logic' / 'slider.rt'
    slider.parent.mkdir()
    slider.write_text('pub fn reset() -> u32 { 2500 }\n')
    original = original.replace('pub struct App', 'mod logic;\npub struct App').replace(
        'Press(2) => 2500', 'Press(2) => logic::slider::reset()')
    source.write_text(original)
    cmd = [cli, 'run', 'android', '--hot', '--serial', args.serial]
    if args.llvm:
        cmd.extend(['--llvm', args.llvm.resolve()])
    with subprocess.Popen(cmd, cwd=project, start_new_session=True, stdout=subprocess.PIPE,
                          env={**os.environ, 'RATTLE_BUILD_STATS': '1'},
                          stderr=subprocess.STDOUT) as watcher:
        try:
            response('Status: ok')
            apk, = (project / 'build').glob('*-hot.apk')
            installed = apk.read_bytes()
            with ZipFile(apk) as files:
                if args.rattle and not args.llvm and 'lib/arm64-v8a/librattle_host.so' not in files.namelist():
                    raise AssertionError('missing portable host')
                if any(s.endswith('.dex') for s in files.namelist()):
                    raise AssertionError('unexpected DEX in hot APK')
            with ZipFile(apk) as archive:
                model = archive.read(next(n for n in archive.namelist() if n.endswith('/librattle.so')))
            other = watch.Hot()
            other.channel = re.search(rb'rt-[a-f0-9]{24}-', model).group().decode()
            other.device = (adb, package, None)
            try:
                # A malformed full image must never reach dlopen. A delta
                # cannot be applied against the initial statically linked app.
                assert other.transfer(io.BytesIO(b'not an ELF'), 10, 0) == 'checksum mismatch'
                packet = watch.delta(b'a' * 8192, b'a' * 8191 + b'b')
                assert other.transfer(io.BytesIO(packet), len(packet), 0) == 'base mismatch'
            finally:
                other.close()
            pid = shell(f'pidof {package}')
            start = screen(False, False)
            shell('input swipe 225 364 591 364 300')
            dragged = screen(True, True)
            new = original.replace('"Reset"', '"Move to 70%"')
            change(new + '\npub fn broken() -> bool { 7u32 }\n', 'bool')
            undo = change(original)
            if not args.llvm:
                assert 'reused checked model' in undo, undo
            change('pub fn reset() -> u32 { false }\n', 'bool', file=slider)
            change('pub fn reset() -> u32 { 2500 }\n', file=slider)
            edit = change(original.replace('"Reset"', '"Clear"'))
            size, wire = map(int, re.search(r'update (\d+) bytes, wire (\d+) bytes', edit).groups())
            assert wire < size, edit
            print(f'Changed button: {wire}/{size} bytes over the wire')
            if not args.llvm and 'reused loaded code' not in edit:
                raise AssertionError(edit)
            level, button = screen(True, True)
            if level != dragged[0] or button == dragged[1]:
                raise AssertionError('literal replacement lost state or kept the previous label')
            # Rejection after a table swap must retain the updated literals,
            # not the original ones from the still-loaded library.
            change(original.replace('VERSION: u32 = 2', 'VERSION: u32 = 3'), 'incompatible snapshot')
            if screen(True, True) != (level, button):
                raise AssertionError('rejected update lost the active literal table')
            change(original)
            change(new.replace('VERSION: u32 = 2', 'VERSION: u32 = 3'), 'incompatible snapshot')
            change(new.replace('level <= 10000', 'level <= 1000'), 'incompatible snapshot')
            change(new.replace('scene_only() -> bool { true }', 'scene_only() -> bool { false }'),
                   'configuration changed')
            if screen(True, True) != dragged:
                raise AssertionError('failed reload changed the old model or screen')
            shell('input tap 375 478')
            if screen(False, False) != start:
                raise AssertionError('old handler was not retained')
            shell('input swipe 225 364 591 364 300')
            previous, button = screen(True, True)
            # The in-memory layout changes; only the serialized contract is stable.
            extended = (new.replace('App { level:', 'App { extra: u64, level:')
                        .replace('Self { level: 2500 }', 'Self { extra: 100, level: 2500 }')
                        .replace('Some(Self { level })', 'Some(Self { extra: 1, level })')
                        .replace('logic::slider::reset()', 'logic::slider::reset() + self.extra as u32'))
            change(extended)
            current, updated = screen(True, True)
            if previous != current or updated == button:
                raise AssertionError('expected preserved percentage and new button')
            # A second app can be packaging or signing against the same
            # installed SDK. Its lock must not block an in-process update.
            with (cli.parent / 'build/android/.lock').open('a') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                change('pub fn reset() -> u32 { 6900 }\n', file=slider)
            shell('input tap 375 478')
            changed, _ = screen(True, False)
            change(original)
            change('pub fn reset() -> u32 { 2500 }\n', file=slider)
            if screen(True, False) != (changed, button):
                raise AssertionError('second generation failed to restore')
            shell('input tap 375 478')
            if screen(False, False) != start or shell(f'pidof {package}') != pid:
                raise AssertionError('original handler not restored in the same process')
            print(f'Passed: failed builds, incompatible versions and restore, nested edits, PID {pid}, input and pixels')
        finally:
            if watcher.poll() is None:
                os.killpg(watcher.pid, signal.SIGINT)
            subprocess.run([*adb, 'uninstall', package], timeout=30)
