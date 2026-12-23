# SPDX-License-Identifier: Apache-2.0
"""Check actual GLES and Vulkan pixels on the disposable API 30 benchmark AVD."""
import argparse
import math
import re
import secrets
import struct
import subprocess
import sys
import zlib
from pathlib import Path
from tempfile import TemporaryDirectory

TESTS = Path(__file__).resolve().parent
sys.path.insert(0, str(TESTS.parent))
import apk


def check(frame, phase):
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

    point = divmod((start - 16) // 4 + round(58 * dp) * width + round(128 * dp), width)
    if phase >= 4:
        # Repeated growth/shrink must repair old pixels, not blend once per
        # acquired image. Both samplers stay live in the same instance batch.
        near(64, 150, (0, 200, 230))
        if not any(min(pixel(x, y)) > 190 for y in range(120, 184) for x in range(128, 224)):
            raise AssertionError('missing white text beside photo')
        near(128, 16, (0, 0, 0))
        filled = pixel(50, 48)
        if not (120 <= filled[0] <= 155 and max(filled[1:]) < 30):
            raise AssertionError(('translucent fill', filled))
        if phase == 5:
            near(160, 48, filled)
        elif max(pixel(160, 48)) > 45:
            raise AssertionError('stale fill after shrinking')
        return point

    reversed_edge = phase >= 2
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
    # A monotone edge can still have the wrong blur radius. Compare the
    # profile with sigma = 18/3 dp, allowing for snapped sample positions.
    reference = [127.5 * (1 + math.erf(x / (6 * math.sqrt(2)))) for x in (-8, -4, 0, 4, 8)]
    if any(abs(value - target) > 22 for value, target in zip(edge, reference)):
        raise AssertionError(('backdrop width', edge, reference))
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
    near(172, 238, (255, 255, 255))
    near(177, 238, (0, 0, 255))  # negative spread, surviving hard edge
    # Only the final panel's child changes in phases 1 and 3. Reusing
    # the glass must not freeze the child or mix up the two captures.
    near(128, 174, (0, 255, 255 if phase % 2 else 0))
    if not 80 < pixel(30, 170)[2] < 170 or not 80 < pixel(164, 216)[0] < 170:
        raise AssertionError('shadow offset, spread or softness')
    return point


def run(serial):
    adb = [apk.ADB, '-s', serial]
    name = 'panels' + secrets.token_hex(4)
    package = 'org.oxura.rattle.test.' + name
    with TemporaryDirectory() as path:
        apk.OUT = Path(path)
        images = apk.OUT / 'images'
        images.mkdir()

        def chunk(kind, data):
            return struct.pack('>I', len(data)) + kind + data + struct.pack('>I', zlib.crc32(kind + data))

        header = struct.pack('>IIBBBBB', 1, 1, 8, 6, 0, 0, 0)
        (images / 'cyan.png').write_bytes(b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', header)
            + chunk(b'IDAT', zlib.compress(bytes([0, 0, 200, 230, 255]))) + chunk(b'IEND', b''))
        for vulkan in (False, True):
            apk.build(TESTS / 'panels.rt', name, package, activity=True, vulkan=vulkan, images=images)
            suffix = apk.apk_suffix(apk.ARM, True, False, False, vulkan)
            apk.run(*adb, 'install', '--no-incremental', apk.OUT / f'{name}{suffix}.apk')
            try:
                apk.run(*adb, 'shell', 'am', 'start', '-W', '-n', package + '/android.app.NativeActivity')
                for i, phase in enumerate((0, 1, 2, 3, 4, 5, 4)):
                    if i:
                        apk.run(*adb, 'shell', 'input', 'tap', str(x), str(y))
                    apk.run(*adb, 'shell', 'uiautomator dump /dev/tty > /dev/null')
                    frame = subprocess.check_output([*adb, 'exec-out', 'screencap'], timeout=8)
                    y, x = check(frame, phase)
                print('Passed:', 'Vulkan' if vulkan else 'GLES', 'backdrop, tint, outline, shadow, photo/text, damage')
            finally:
                apk.run(*adb, 'uninstall', package)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('serial')
    args = parser.parse_args()
    if not re.fullmatch(r'emulator-\d+', args.serial):
        parser.error('use a disposable emulator')
    run(args.serial)
