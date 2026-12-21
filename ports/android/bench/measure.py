# SPDX-License-Identifier: Apache-2.0
"""Compare the Level apps and parcel catalogs on a disposable API 30 emulator."""
import argparse
import json
import re
import statistics
import subprocess
import xml.etree.ElementTree as ET


APPS = (
    'org.oxura.rattle.level/org.oxura.rattle.RattleActivity',
    'org.oxura.bench.javaviews/org.oxura.bench.Level',
    'org.oxura.bench.views/org.oxura.bench.Level',
    'org.oxura.bench.compose/org.oxura.bench.Level',
)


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


def timings(layer):
    lines = shell(f'dumpsys SurfaceFlinger --latency "{layer}"').splitlines()
    present = [int(row.split()[1]) for row in lines[1:] if row.strip()]
    return int(lines[0]), sorted(t for t in present if 0 < t < 2**63 - 1)


def measure(component):
    pkg = component.split('/')[0]
    out = shell(f'am force-stop {pkg}; cat /proc/uptime; am start -W -n {component}')
    if 'LaunchState: COLD' not in out:
        raise RuntimeError(out)
    start = float(out.split()[0])
    nodes = controls()
    prefix = ('SurfaceView - ' if component.startswith('org.oxura.rattle.') else '') + component + '#'
    layer, = [s for s in shell('dumpsys SurfaceFlinger --list').splitlines() if s.startswith(prefix)]
    period, initial = timings(layer)
    pss = int(re.search(r'TOTAL PSS:\s+(\d+)', shell(f'dumpsys meminfo {pkg}'))[1])
    if component in CATALOGS:
        if '50000 parcels' not in nodes or 'Parcel 1' not in nodes:
            raise RuntimeError(nodes)
        left, top, right, bottom = nodes['Find 42']
        shell(f'input tap {(left + right) // 2} {(top + bottom) // 2}')
        result = controls()
        if not {'2475 parcels', 'Show all', 'Parcel 42', 'Parcel 142'} <= result.keys():
            raise RuntimeError(result)
        micros, = [int(s.split()[1]) for s in result if re.fullmatch(r'Scan: \d+ us', s)]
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
    if '25%' not in nodes or 'Reset' not in nodes:
        raise RuntimeError(nodes)
    left, top, right, bottom = nodes['Level control']
    x = (right - left) * 27 // 100
    stamps = shell('CLASSPATH=/data/local/tmp/pulse.jar app_process /system/bin Pulse '
                   f'{left + x} {right - x} {(top + bottom) // 2}')
    _, move, up = map(int, stamps.split())
    _, presented = timings(layer)
    frames = [t for t in presented if move <= t < up]
    if not frames or not any(re.fullmatch(r'7\d%', s) for s in controls()):
        raise RuntimeError(f'{pkg}: no slider response before release or unexpected value')
    left, top, right, bottom = nodes['Reset']
    shell(f'input tap {(left + right) // 2} {(top + bottom) // 2}')
    if '25%' not in controls():
        raise RuntimeError(f'{pkg}: reset failed')
    return dict(period_ns=period, activity_ms=int(re.search(r'TotalTime: (\d+)', out)[1]),
                first_surface_ms=round(initial[0] / 1e6 - start * 1000), pss_kib=pss,
                move_present_ms=round((frames[0] - move) / 1e6, 2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('serial')
    parser.add_argument('--runs', type=int, default=5)
    parser.add_argument('--catalog', action='store_true', help='filter 50,000 labels and scroll the first 512 hits')
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    apps = CATALOGS if args.catalog else APPS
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
