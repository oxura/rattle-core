# SPDX-License-Identifier: Apache-2.0
"""Check actual GLES and Vulkan pixels on the disposable API 30 benchmark AVD."""
import argparse
import re
import secrets
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

TESTS = Path(__file__).resolve().parent
sys.path.insert(0, str(TESTS.parent))
import apk


def check(frame, reversed_edge):
    width, height, fmt = struct.unpack_from('<III', frame)
    if fmt != 1 or len(frame) != 16 + width * height * 4:
        raise AssertionError('expected API 30 RGBA8888 screencap')
    # Locate the 256 dp calibration strip, independent of status bar insets.
    marker = bytes.fromhex('ff00ffff')
    start = frame.find(marker * 128, 16)
    if start < 0:
        raise AssertionError('missing calibration strip')
    end = start
    while frame[end:end+4] == marker:
        end += 4
    dp = (end - start) / (256 * 4)

    def pixel(x, y):
        i = start + (round(y * dp) * width + round(x * dp)) * 4
        return tuple(frame[i:i+3])

    def near(x, y, expected):
        actual = pixel(x, y)
        if any(abs(a - b) > 6 for a, b in zip(actual, expected)):
            raise AssertionError((x, y, expected, actual))

    # Untinted blur must mix the two sides, leave the reference edge sharp
    # and reverse when only the earlier layers change. The child stays sharp.
    left, right = (255, 0) if reversed_edge else (0, 255)
    near(126, 20, (left,) * 3)
    near(130, 20, (right,) * 3)
    near(49, 31, (left,) * 3)  # outside the rounded corner
    edge = [pixel(x, 45)[0] for x in (120, 124, 128, 132, 136)]
    if reversed_edge:
        edge.reverse()
    if not (5 < edge[0] < edge[1] < edge[2] < edge[3] < edge[4] < 250 and 88 < edge[2] < 168):
        raise AssertionError(('backdrop gradient', edge))
    near(128, 58, (0, 255, 0))
    near(70, 32, (220, 0, 35))
    near(190, 32, (28, 0, 227))
    # Shadow must remain outside the translucent panel. Its spread puts the
    # half-coverage point 18 dp left of the panel despite a 14 dp offset.
    near(80, 175, (128, 0, 0))
    near(180, 175, (255, 127, 127))
    near(42, 170, (0, 68, 238))
    near(22, 170, (0, 0, 0))
    near(90, 237, (0, 0, 0))  # negative spread erased the caster before blur
    if not 80 < pixel(30, 170)[2] < 170 or not 80 < pixel(164, 216)[0] < 170:
        raise AssertionError('shadow offset, spread or softness')
    return divmod((start - 16) // 4 + round(58 * dp) * width + round(128 * dp), width)


def run(serial):
    adb = [apk.ADB, '-s', serial]
    name = 'panels' + secrets.token_hex(4)
    package = 'org.oxura.rattle.test.' + name
    with TemporaryDirectory() as path:
        apk.OUT = Path(path)
        for vulkan in (False, True):
            apk.build(TESTS / 'panels.rt', name, package, activity=True, vulkan=vulkan)
            suffix = apk.apk_suffix(apk.ARM, True, False, False, vulkan)
            apk.run(*adb, 'install', '--no-incremental', apk.OUT / f'{name}{suffix}.apk')
            try:
                apk.run(*adb, 'shell', 'am', 'start', '-W', '-n', package + '/android.app.NativeActivity')
                for reversed_edge in (False, True):
                    apk.run(*adb, 'shell', 'uiautomator dump /dev/tty > /dev/null')
                    frame = subprocess.check_output([*adb, 'exec-out', 'screencap'], timeout=8)
                    y, x = check(frame, reversed_edge)
                    if not reversed_edge:
                        apk.run(*adb, 'shell', 'input', 'tap', str(x), str(y))
                print('Passed:', 'Vulkan' if vulkan else 'GLES', 'live backdrop, tint, outline, shadow')
            finally:
                apk.run(*adb, 'uninstall', package)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('serial')
    args = parser.parse_args()
    if not re.fullmatch(r'emulator-\d+', args.serial):
        parser.error('use a disposable emulator')
    run(args.serial)
