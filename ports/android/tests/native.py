# SPDX-License-Identifier: Apache-2.0
"""Check a slider and a virtual list on the disposable API 30 benchmark AVD."""
import argparse
import re
import secrets
import struct
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
from pathlib import Path
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import apk

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('serial')
parser.add_argument('--llvm', action='store_true', help='install the LLVM variants instead')
parser.add_argument('--abi', choices=apk.TRIPLES, default=apk.ARM)
parser.add_argument('--native-text', action='store_true', help='install the API 29+ text variants')
parser.add_argument('--vulkan', action='store_true', help='test the Vulkan variants instead of GLES')
args = parser.parse_args()
if args.abi == apk.X64 and not args.llvm:
    parser.error('--abi x86_64 requires --llvm')
if not re.fullmatch(r'emulator-\d+', args.serial):
    parser.error('use a disposable emulator')
adb = ['adb', '-s', args.serial]
output = Path(__file__).resolve().parents[3] / 'build/android'


def shell(command):
    return subprocess.check_output([*adb, 'shell', command], text=True, timeout=15).strip()


def launch(package):
    shell(f'am start -W -a android.intent.action.MAIN -c android.intent.category.LAUNCHER '
          f'-f 0x10200000 -n {package}/android.app.NativeActivity')


def start(name):
    package = 'org.oxura.rattle.scene.' + name
    suffix = apk.apk_suffix(args.abi, True, args.llvm, args.native_text, args.vulkan)
    path = output / (name + suffix + '.apk')
    with ZipFile(path) as archive:
        archive.getinfo(f'lib/{args.abi}/librattle.so')
        if ('assets/scene_vert.spv' in archive.namelist()) != args.vulkan:
            raise AssertionError('wrong renderer assets')
        if any(path.endswith('.dex') for path in archive.namelist()):
            raise AssertionError('unexpected DEX in NativeActivity package')
    subprocess.run([*adb, 'install', '--no-incremental', '-r', path], check=True, timeout=30)
    if 'primaryCpuAbi=' + args.abi not in shell(f'dumpsys package {package}'):
        raise AssertionError(f'Android did not select {args.abi} for {package}')
    shell(f'am force-stop {package}')
    launch(package)
    return package


def restart(package):
    pid = shell(f'pidof {package}')
    background()
    shell(f'am kill {package}')
    launch(package)
    if shell(f'pidof {package}') == pid:
        raise AssertionError('Android kept the original process alive')


def background():
    shell('input keyevent HOME')
    shell('uiautomator dump /dev/tty > /dev/null')


def pixels():
    raw = subprocess.check_output([*adb, 'exec-out', 'screencap'], timeout=8)
    w, h, fmt = struct.unpack_from('<III', raw)
    if (w, h, fmt) != (750, 1500, 1) or len(raw) != 16 + w*h*4:
        raise AssertionError('expected API 30, 750x1500 RGBA8888 portrait')
    return memoryview(raw)[16:]


def level(high):
    # Read the actual fill rather than a counter in the code under test.
    # The first frame can arrive after ActivityManager reports the launch.
    # Wait for system transitions before comparing glyphs. In particular
    # an animating launch can already expose part of the slider track.
    shell('uiautomator dump /dev/tty > /dev/null')
    deadline = time.monotonic() + 8
    while time.monotonic() < deadline:
        frame = pixels()
        row = frame[364*750*4:365*750*4]
        accent, track = bytes.fromhex('006953'), bytes.fromhex('dbe5e3')
        middle = accent if high else track
        if row[100*4:100*4+3] == accent and row[400*4:400*4+3] == middle and row[660*4:660*4+3] == track:
            return bytes(frame[180*750*4:315*750*4])
    raise AssertionError(f'expected slider fill above midpoint: {high}')


def list_position():
    shell('uiautomator dump /dev/tty > /dev/null')
    frame = pixels()
    # Compare the ink baselines, not antialiasing differences between
    # independently packed atlases. Ignore the system status bar.
    lines = []
    previous = False
    for y in range(52, 1500):
        ink = min(frame[(y*750+60)*4:(y*750+400)*4:4]) < 128
        if ink and not previous:
            lines.append(y)
        previous = ink
    if len(lines) < 10 or any(b-a != 112 for a, b in zip(lines, lines[1:])):
        raise AssertionError(('expected consecutive 56 dp parcel rows', lines))
    return lines


if args.native_text:
    with TemporaryDirectory() as scratch:
        folder = Path(scratch)
        apk.OUT = folder
        name = 'text' + secrets.token_hex(6)
        app = 'org.oxura.rattle.test.' + name
        lib = folder / 'librattle.so'
        apk.run(apk.clang(args.abi, 29), '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared',
                '-Wl,-z,defs,-z,max-page-size=16384', f'-DTEST_TAG="{name}"', '-I', apk.PORT, '-I',
                apk.NDK_ROOT / 'sources/android/native_app_glue', apk.PORT / 'tests/text.c',
                *apk.text_flags(args.abi), '-lz', '-landroid', '-llog', '-o', lib)
        (folder / 'debug.p12').symlink_to(output / 'debug.p12')
        apk.package(folder, [lib], name, app, activity=True, native_text=True, abi=args.abi)
        suffix = apk.apk_suffix(args.abi, True, False, True)
        apk.run(*adb, 'install', '--no-incremental', folder / f'{name}{suffix}.apk')
        try:
            # The probe finishes before drawing a window. Wait for its
            # unique completion record, not ActivityManager's first frame.
            shell(f'am start -n {app}/android.app.NativeActivity')
            result = shell(f'logcat -m 1 -v raw -s {name}:I')
            if 'Passed: native shaping' not in result:
                raise AssertionError(result)
            print(result)
        finally:
            apk.run(*adb, 'uninstall', app)

package = start('level')
initial = level(False)
shell('input swipe 225 364 560 364 350')
changed = level(True)
if initial == changed:
    raise AssertionError('the dependent percentage label did not update')
pid = shell(f'pidof {package}')
background()
launch(package)
if level(True) != changed or shell(f'pidof {package}') != pid:
    raise AssertionError('slider changed or process restarted when recreating the surface')
restart(package)
if level(True) != changed:
    raise AssertionError('slider and label were not restored in a new process')
shell('input tap 375 478')
if level(False) != initial:
    raise AssertionError('Reset failed to restore the original label')
print('Passed: no DEX, native input, keyed label, surface recreation, process death, reset')

package = start('catalog')
shell('uiautomator dump /dev/tty > /dev/null')
shell('input keyevent KEYCODE_MOVE_END')
bottom = list_position()
restart(package)
if list_position() != bottom:
    raise AssertionError('restored list position shifted under the status bar')
print('Passed: last page retained below system bars in a new process')
