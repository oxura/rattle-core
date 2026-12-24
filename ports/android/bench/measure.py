# SPDX-License-Identifier: Apache-2.0
"""Compare Level apps and parcel catalogs on a dedicated Android test device."""
import argparse
import csv
import io
import json
import re
import shlex
import statistics
import struct
import subprocess
import tempfile
import time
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


def elapsed(nodes, label, unit='us'):
    value, = [int(s.split()[-2]) for s in nodes if re.fullmatch(label + r': \d+ ' + unit, s)]
    return value


def pss_kib(pkg):
    return int(re.search(r'TOTAL PSS:\s+(\d+)', shell(f'dumpsys meminfo {pkg}'))[1])


def timings(layer):
    lines = shell(f'dumpsys SurfaceFlinger --latency {shlex.quote(layer)}').splitlines()
    if not lines or not lines[0].isdigit() or not int(lines[0]):
        raise RuntimeError(f'no SurfaceFlinger latency data for {layer!r}')
    present = [int(row.split()[1]) for row in lines[1:] if row.strip()]
    return int(lines[0]), sorted(t for t in present if 0 < t < 2**63 - 1)


def surface(component):
    # Older releases name the buffer layer directly; BLAST may also list
    # a container with the same activity. Only accept one live buffer stream.
    view = component in (APPS[0], CATALOGS[0])
    candidates = []
    for layer in shell('dumpsys SurfaceFlinger --list').splitlines():
        if not layer.startswith(('SurfaceView', component)) or component not in layer:
            continue
        if view != layer.startswith('SurfaceView'):
            continue
        period, frames = timings(layer)
        if frames:
            candidates.append((layer, period, frames))
    if len(candidates) != 1:
        raise RuntimeError(f'{component}: expected one measured app surface, got {len(candidates)}')
    return candidates[0]


def slider(high=False):
    # NativeActivity exposes no accessibility nodes. Find the filled and
    # unfilled track around the white thumb, then the solid Reset button.
    raw = subprocess.check_output(['adb', '-s', args.serial, 'exec-out', 'screencap'], timeout=10)
    w, h, fmt = struct.unpack_from('<III', raw)
    header = len(raw) - w*h*4
    if fmt != 1 or header not in (12, 16) or w >= h:
        raise RuntimeError('expected an RGBA8888 portrait screenshot')
    accent, track, white = (bytes.fromhex(c) for c in ('006953ff', 'dbe5e3ff', 'ffffffff'))
    thumb, button = [], []
    for y in range(h):
        start = header + y*w*4
        row = raw[start:start + w*4]
        left, right = row.find(accent), row.rfind(track)
        if left < 0:
            continue
        if right - left > w and left % 4 == right % 4 == 0:
            a, b = row.find(white, left, right), row.rfind(white, left, right)
            if left < a < b < right:
                thumb.append(((a + b) // 8, y, (left + right) // 8, (right - left) // 4))
        elif thumb and row.count(accent) > thumb[-1][3] // 2:
            button.append(y)
    if not thumb or not button:
        raise RuntimeError('cannot locate Level controls; use default font scale, light mode and an unobstructed screen')
    x, y, center, span = thumb[len(thumb) // 2]
    fraction = (x - center) / span
    if not 0.18 < (fraction if high else -fraction) < 0.26:
        raise RuntimeError(f'unexpected slider position: {fraction + 0.5:.2f}')
    return x, 2*center - x, y, center, button[len(button) // 2]


def power_rails(rows, start, end):
    # ODPM reports cumulative microjoules since boot. Only use samples
    # inside the gesture; never extrapolate across a reset or a long gap.
    rails = {}
    for track, name, ts, energy in rows:
        if start <= int(ts) <= end:
            rails.setdefault((track, name), []).append((int(ts), float(energy)))
    result = []
    for (_, name), data in rails.items():
        span = data[-1][0] - data[0][0]
        if span < (end - start) * 0.8:
            continue
        if any(not 0 < t1 - t0 <= 750_000_000 or e1 < e0
               for (t0, e0), (t1, e1) in zip(data, data[1:])):
            continue
        delta = data[-1][1] - data[0][1]
        result.append(dict(rail=name, span_ms=round(span / 1e6, 2),
                           energy_uj=delta, mean_mw=round(delta * 1e6 / span, 2)))
    return result


def sweep(component, down, move_to, y):
    config = b'''buffers { size_kb: 2048 fill_policy: DISCARD }
duration_ms: 7000
data_sources { config { name: "android.power" android_power_config {
  battery_poll_ms: 250 collect_power_rails: true
} } }
'''
    # Stream to the host. No trace left on the device, no trace upload.
    with tempfile.NamedTemporaryFile() as trace:
        with subprocess.Popen(['adb', '-s', args.serial, 'shell', '-T', 'perfetto --txt -c - -o -'],
                              stdin=subprocess.PIPE, stdout=trace) as proc:
            proc.stdin.write(config)
            proc.stdin.close()
            stamps = shell('CLASSPATH=/data/local/tmp/pulse.jar app_process /system/bin Pulse '
                           f'{down} {move_to} {y} sweep')
            start, end, moves = map(int, stamps.split())
            if proc.wait(timeout=12) or moves != 250 or not 4_900_000_000 <= end - start <= 5_500_000_000:
                raise RuntimeError('incomplete Perfetto trace or sweep; rebuild pulse.jar and check device load')
        if component == NATIVE:
            slider(high=True)
        elif not any(re.fullmatch(r'7\d%', node) for node in controls()):
            raise RuntimeError('slider did not reach the requested position')
        sql = """SELECT t.id, t.name, c.ts, c.value
                 FROM counter c JOIN counter_track t ON c.track_id = t.id
                 WHERE t.type = 'power_rails' ORDER BY t.id, c.ts"""
        raw = subprocess.check_output([args.power, 'query', '--format', 'csv', trace.name, sql],
                                      text=True, timeout=30)
    rows = csv.reader(io.StringIO(raw))
    next(rows, None)
    rails = power_rails(rows, start, end)
    return dict(moves=moves, duration_ms=round((end - start) / 1e6, 2),
                status='measured' if rails else 'unavailable', device_rails=rails)


def thermal():
    # The battery sensor is not a CPU or chassis temperature. The framework
    # status is a severity level; it may be missing on a vendor build.
    status = re.search(r'Thermal Status:\s*(\d+)', shell('dumpsys thermalservice'))
    temp = re.search(r'^\s*temperature:\s*(-?\d+)', shell('dumpsys battery'), re.M)
    return {'thermal_status': int(status[1]) if status else None,
            'battery_c': int(temp[1]) / 10 if temp else None}


def sustain(component, layer, period, down, move_to, y):
    before = thermal() if not emulated else None
    command = f'CLASSPATH=/data/local/tmp/pulse.jar app_process /system/bin Pulse {down} {move_to} {y} sustain {args.sustain}'
    result = presentations(command, layer, period, args.sustain)
    after = thermal() if not emulated else None
    if component == NATIVE:
        slider(high=True)
    elif not any(re.fullmatch(r'7\d%', node) for node in controls()):
        raise RuntimeError('sustained input did not reach the requested position')
    return dict(**result, before=before, after=after)


def presentations(command, layer, period, seconds, sample=None):
    shell('dumpsys SurfaceFlinger --latency-clear')
    frames = set()
    # Read the bounded presentation history during the gesture. Require an
    # overlap between full buffers instead of silently undercounting frames.
    with subprocess.Popen(['adb', '-s', args.serial, 'shell', command], stdout=subprocess.PIPE, text=True) as proc:
        try:
            deadline = time.monotonic() + seconds * 2 + 10
            while True:
                try:
                    proc.wait(timeout=0.4)
                except subprocess.TimeoutExpired:
                    if time.monotonic() > deadline:
                        raise RuntimeError('sustained input timed out')
                if sample is not None and proc.returncode is None:
                    sample()
                refresh, latest = timings(layer)
                if refresh != period:
                    raise RuntimeError('refresh rate changed during sustained input')
                if len(latest) >= 126 and frames.isdisjoint(latest):
                    raise RuntimeError('presentation history overflow; cannot compare runs')
                frames.update(latest)
                if proc.returncode is not None:
                    break
            if proc.returncode:
                raise RuntimeError('sustained input failed; rebuild pulse.jar')
            start, end, moves = map(int, proc.stdout.read().split())
        finally:
            if proc.returncode is None:
                proc.kill()
    times = sorted(t for t in frames if start <= t <= end)
    if moves != seconds * 120 or end <= start or len(times) < 3:
        raise RuntimeError('incomplete input or presentation history')
    intervals = [b - a for a, b in zip(times, times[1:])]
    quantiles = statistics.quantiles(intervals, n=100, method='inclusive')
    # A missing presentation need not be a missed deadline: the app might
    # not have requested a frame, or the input driver may have stalled.
    return dict(duration_ms=round((end - start) / 1e6, 2), moves=moves, frames=len(times),
                fps=round(len(times) * 1e9 / (end - start), 2), period_ns=period,
                interval_p95_ms=round(quantiles[94] / 1e6, 2), interval_p99_ms=round(quantiles[98] / 1e6, 2),
                gaps_over_1_5_periods=sum(gap * 2 > period * 3 for gap in intervals),
                empty_intervals=sum(max(0, (gap + period // 2) // period - 1) for gap in intervals))


def measure(component):
    pkg = component.split('/')[0]
    out = shell(f'am force-stop {pkg}; cat /proc/uptime; am start -W -n {component}')
    if 'LaunchState: COLD' not in out:
        raise RuntimeError(out)
    start = float(out.split()[0])
    nodes = controls()
    native = component == NATIVE
    layer, period, initial = surface(component)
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
                        lookup_us=elapsed(result, 'Lookup', 'ns') / 1000, refine_us=elapsed(refined, 'Refine'))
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
        down, move_to, y, reset_x, reset_y = slider()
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
        slider(high=True)
    else:
        if not any(re.fullmatch(r'7\d%', s) for s in controls()):
            raise RuntimeError(f'{pkg}: unexpected slider value')
        left, top, right, bottom = nodes['Reset']
        reset_x, reset_y = (left + right) // 2, (top + bottom) // 2
    reset = int(shell('CLASSPATH=/data/local/tmp/pulse.jar app_process /system/bin Pulse '
                      f'tap {reset_x} {reset_y}'))
    result = controls()
    if native:
        slider()
    elif '25%' not in result:
        raise RuntimeError(f'{pkg}: reset failed')
    refresh, after = timings(layer)
    response = next((t for t in after if t >= reset), None)
    if response is None or refresh != period:
        raise RuntimeError(f'{pkg}: no comparable Reset presentation')
    if args.power:
        print(json.dumps({'activity': component, 'power': sweep(component, down, move_to, y)}), flush=True)
    if args.sustain:
        print(json.dumps({'activity': component, 'sustained': sustain(component, layer, period, down, move_to, y)}), flush=True)
    return dict(period_ns=period, activity_ms=int(re.search(r'TotalTime: (\d+)', out)[1]),
                first_surface_ms=round(initial[0] / 1e6 - start * 1000), pss_kib=pss,
                initial_buffers=len(initial), release_buffers=sum(up <= t < reset for t in after),
                move_present_ms=round((frames[0] - move) / 1e6, 2),
                reset_present_ms=round((response - reset) / 1e6, 2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('serial')
    parser.add_argument('--runs', type=int, default=5)
    parser.add_argument('--native', action='store_true', help='include NativeActivity in the Level comparison')
    parser.add_argument('--duel', action='store_true', help='compare just native Rattle and Kotlin Compose Level')
    parser.add_argument('--sustain', type=int, metavar='SECONDS', help='odd count of 1-second passes, 1..599')
    parser.add_argument('--require-arm64', action='store_true', help='reject emulators, translated and non-arm64 hosts')
    parser.add_argument('--power', metavar='TRACE_PROCESSOR', help='record device power rails for a separate Level sweep')
    parser.add_argument('--catalog', action='store_true', help='filter 50,000 labels and scroll the results')
    parser.add_argument('--index', action='store_true', help='measure optional index construction, lookup and refinement separately')
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    if args.sustain is not None and (args.sustain not in range(1, 600, 2) or args.catalog or args.index or args.power):
        parser.error('--sustain requires an odd number of seconds from 1 to 599, Level only, separately from --power')
    if args.power and (args.catalog or args.index):
        parser.error('--power is only available for Level')
    apps = CATALOGS[:1] if args.index else CATALOGS if args.catalog else APPS
    if args.native:
        if args.catalog or args.index:
            parser.error('--native is only available for Level')
        apps = (*APPS, NATIVE)
    if args.duel:
        if args.native or args.catalog or args.index:
            parser.error('--duel selects two Level apps; do not combine with --native, --catalog or --index')
        apps = (NATIVE, APPS[-1])
    props = ('ro.product.model', 'ro.build.version.sdk', 'ro.product.cpu.abi',
             'ro.kernel.qemu', 'ro.boot.qemu', 'ro.dalvik.vm.native.bridge')
    device = {key: shell(f'getprop {key}').strip() for key in props}
    emulated = args.serial.startswith('emulator-') or any(device[p] == '1' for p in props[3:5])
    if args.require_arm64 and (emulated or device[props[2]] != 'arm64-v8a' or device[props[5]] not in ('', '0')):
        parser.error(f'expected an ARM64 test device without native translation, got {device}')
    # A native bridge may be installed even when this process runs directly.
    # Check PackageManager's selection, not the device's supported ABI list.
    abis = {}
    for app in apps:
        package = app.split('/')[0]
        if package.startswith('org.oxura.rattle.'):
            match = re.search(r'\bprimaryCpuAbi=(\S+)', shell(f'dumpsys package {package}'))
            if not match or match[1] not in ('arm64-v8a', 'x86_64'):
                parser.error(f'could not identify the installed ABI of {package}')
            abis[package] = match[1]
    if len(set(abis.values())) != 1 or (args.require_arm64 and 'arm64-v8a' not in abis.values()):
        parser.error(f'expected matching Rattle APK architectures, got {abis}')
    print(json.dumps({'device': device, 'emulator_detected': emulated, 'rattle_abis': abis,
                      'size': shell('wm size').strip(), 'density': shell('wm density').strip()}), flush=True)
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
