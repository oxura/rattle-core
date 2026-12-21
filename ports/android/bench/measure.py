# SPDX-License-Identifier: Apache-2.0
"""Compare the Level apps and parcel catalogs on a disposable API 30 emulator."""
import argparse
import json
import re
import statistics
import struct
import subprocess
import xml.etree.ElementTree as ET


APPS = (
    'org.oxura.rattle.level/org.oxura.rattle.RattleActivity',
    'org.oxura.bench.javaviews/org.oxura.bench.Level',
    'org.oxura.bench.views/org.oxura.bench.Level',
    'org.oxura.bench.compose/org.oxura.bench.Level',
)


NATIVE = 'org.oxura.rattle.scene.level/android.app.NativeActivity'


CATALOGS = (
    'org.oxura.rattle.catalog/org.oxura.rattle.RattleActivity',
    'org.oxura.bench.catalog/org.oxura.bench.Level',
    'org.oxura.bench.catalogcompose/org.oxura.bench.Level',
)


def shell(command):
    return subprocess.check_output(['adb', '-s', args.serial, 'shell', command], text=True, timeout=20)


def controls():
    raw = subprocess.check_output(['adb', '-s', args.serial, 'exec-out', 'uiautomator', 'dump', '/dev/tty'],
                                  text=True, timeout=20)
    xml = raw[:raw.index('</hierarchy>') + len('</hierarchy>')]
    nodes = {}
    for node in ET.fromstring(xml).iter('node'):
        label = node.get('text') or node.get('content-desc')
        if label:
            nodes[label] = list(map(int, re.findall(r'\d+', node.get('bounds'))))
    return nodes


def tap(nodes, label):
    left, top, right, bottom = nodes[label]
    shell(f'input tap {(left + right) // 2} {(top + bottom) // 2}')
    return controls()


def elapsed(nodes, label):
    value, = [int(s.split()[-2]) for s in nodes if re.fullmatch(label + r': \d+ us', s)]
    return value


def pss_kib(pkg):
    return int(re.search(r'TOTAL PSS:\s+(\d+)', shell(f'dumpsys meminfo {pkg}'))[1])


def timings(layer):
    lines = shell(f'dumpsys SurfaceFlinger --latency "{layer}"').splitlines()
    present = [int(row.split()[1]) for row in lines[1:] if row.strip()]
    return int(lines[0]), sorted(t for t in present if 0 < t < 2**63 - 1)


def check_thumb(x):
    # NativeActivity has no accessibility nodes. On the fixed benchmark
    # viewport check the actual thumb, filled track and unfilled track.
    raw = subprocess.check_output(['adb', '-s', args.serial, 'exec-out', 'screencap'], timeout=10)
    if len(raw) != 16 + 750*1500*4 or struct.unpack_from('<III', raw) != (750, 1500, 1):
        raise RuntimeError('--native requires the 750x1500 API 30 benchmark emulator')
    row = memoryview(raw)[16+364*750*4:]
    for column, color in ((x-34, '006953'), (x, 'ffffff'), (x+34, 'dbe5e3')):
        if row[4*column:4*column+3] != bytes.fromhex(color):
            raise RuntimeError(f'native slider thumb not at {x}; check density, font scale and theme')


def measure(component):
    pkg = component.split('/')[0]
    out = shell(f'am force-stop {pkg}; cat /proc/uptime; am start -W -n {component}')
    if 'LaunchState: COLD' not in out:
        raise RuntimeError(out)
    start = float(out.split()[0])
    nodes = controls()
    native = component == NATIVE
    prefix = ('SurfaceView - ' if component in (APPS[0], CATALOGS[0]) else '') + component + '#'
    layer, = [s for s in shell('dumpsys SurfaceFlinger --list').splitlines() if s.startswith(prefix)]
    period, initial = timings(layer)
    pss = pss_kib(pkg)
    if component in CATALOGS:
        if '50000 parcels' not in nodes or 'Parcel 1' not in nodes:
            raise RuntimeError(nodes)
        if args.index:
            built = tap(nodes, 'Build index')
            cost = elapsed(built, 'Index build')
            indexed = pss_kib(pkg)
            result = tap(built, 'Find 42')
            if not {'2475 parcels', 'Parcel 42', 'Parcel 142'} <= result.keys():
                raise RuntimeError(result)
            refined = tap(result, 'Refine to 420')
            if not {'200 parcels', 'Parcel 420', 'Parcel 1420'} <= refined.keys():
                raise RuntimeError(refined)
            return dict(pss_kib=pss, indexed_pss_kib=indexed, build_us=cost,
                        lookup_us=elapsed(result, 'Lookup'), refine_us=elapsed(refined, 'Refine'))
        left, _, right, _ = nodes['Find 42']
        result = tap(nodes, 'Find 42')
        if not {'2475 parcels', 'Show all', 'Parcel 42', 'Parcel 142'} <= result.keys():
            raise RuntimeError(result)
        micros = elapsed(result, 'Scan')
        swipe = (left + right) // 2
        height = int(re.findall(r'\d+x(\d+)', shell('wm size'))[-1])
        shell(f'dumpsys SurfaceFlinger --latency-clear; input swipe {swipe} {height * 4 // 5} '
              f'{swipe} {height // 5} 900')
        _, presented = timings(layer)
        intervals = [(b - a) / 1e6 for a, b in zip(presented, presented[1:])]
        if len(intervals) < 2 or 'Parcel 42' in controls():
            raise RuntimeError(f'{pkg}: list did not scroll')
        return dict(period_ns=period, pss_kib=pss, scan_us=micros, intervals=len(intervals),
                    scroll_p95_ms=round(statistics.quantiles(intervals, n=20, method='inclusive')[18], 2))
    if native:
        check_thumb(225)
        down, move_to, y = 224, 526, 364
    else:
        if '25%' not in nodes or 'Reset' not in nodes:
            raise RuntimeError(nodes)
        left, top, right, bottom = nodes['Level control']
        x = (right - left) * 27 // 100
        down, move_to, y = left + x, right - x, (top + bottom) // 2
    stamps = shell('CLASSPATH=/data/local/tmp/pulse.jar app_process /system/bin Pulse '
                   f'{down} {move_to} {y}')
    _, move, up = map(int, stamps.split())
    _, presented = timings(layer)
    frames = [t for t in presented if move <= t < up]
    if not frames:
        raise RuntimeError(f'{pkg}: no slider response before release')
    if native:
        check_thumb(move_to)
        shell('input tap 375 478')
        check_thumb(225)
    else:
        if not any(re.fullmatch(r'7\d%', s) for s in controls()):
            raise RuntimeError(f'{pkg}: unexpected slider value')
        if '25%' not in tap(nodes, 'Reset'):
            raise RuntimeError(f'{pkg}: reset failed')
    return dict(period_ns=period, activity_ms=int(re.search(r'TotalTime: (\d+)', out)[1]),
                first_surface_ms=round(initial[0] / 1e6 - start * 1000), pss_kib=pss,
                move_present_ms=round((frames[0] - move) / 1e6, 2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('serial')
    parser.add_argument('--runs', type=int, default=5)
    parser.add_argument('--native', action='store_true', help='include NativeActivity in the Level comparison')
    parser.add_argument('--catalog', action='store_true', help='filter 50,000 labels and scroll the results')
    parser.add_argument('--index', action='store_true', help='measure optional index construction, lookup and refinement separately')
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    apps = CATALOGS[:1] if args.index else CATALOGS if args.catalog else APPS
    if args.native:
        if args.catalog or args.index:
            parser.error('--native is only available for Level')
        apps = (*APPS, NATIVE)
    samples = {app: [] for app in apps}
    for i in range(args.runs):
        for j in range(len(apps)):
            app = apps[(i + j) % len(apps)]
            sample = measure(app)
            samples[app].append(sample)
            print(json.dumps({'run': i + 1, 'activity': app, **sample}), flush=True)
    for app, rows in samples.items():
        medians = {key: statistics.median(row[key] for row in rows) for key in rows[0]}
        print(json.dumps({'activity': app, 'median': medians}))
