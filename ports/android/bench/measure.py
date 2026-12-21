# SPDX-License-Identifier: Apache-2.0
"""Compare the three Level apps on an unlocked disposable API 30 emulator."""
import argparse
import json
import re
import statistics
import subprocess
import xml.etree.ElementTree as ET


APPS = (
    'org.oxura.rattle.level/org.oxura.rattle.RattleActivity',
    'org.oxura.bench.views/org.oxura.bench.Level',
    'org.oxura.bench.compose/org.oxura.bench.Level',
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
    if '25%' not in nodes or 'Reset' not in nodes:
        raise RuntimeError(nodes)
    prefix = ('SurfaceView - ' if component == APPS[0] else '') + component + '#'
    layer, = [s for s in shell('dumpsys SurfaceFlinger --list').splitlines() if s.startswith(prefix)]
    period, initial = timings(layer)
    pss = int(re.search(r'TOTAL PSS:\s+(\d+)', shell(f'dumpsys meminfo {pkg}'))[1])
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
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    samples = {app: [] for app in APPS}
    for i in range(args.runs):
        for j in range(len(APPS)):
            app = APPS[(i + j) % len(APPS)]
            sample = measure(app)
            samples[app].append(sample)
            print(json.dumps({'run': i + 1, 'activity': app, **sample}), flush=True)
    for app, rows in samples.items():
        medians = {key: statistics.median(row[key] for row in rows) for key in rows[0]}
        print(json.dumps({'activity': app, 'median': medians}))
