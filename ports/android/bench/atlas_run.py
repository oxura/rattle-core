# SPDX-License-Identifier: Apache-2.0
"""Run staged Atlas apps on a disposable rooted API 30 emulator. Never touches production IDs."""
import argparse
from contextlib import ExitStack
from http.server import BaseHTTPRequestHandler, HTTPServer
from itertools import pairwise
import json
from pathlib import Path
import re
import sqlite3
import struct
from statistics import median
import subprocess
from threading import Thread
import time
from urllib.parse import parse_qs, urlsplit

from atlas import APPS, PORT
import measure


class Weather(BaseHTTPRequestHandler):
    requests = 0

    def do_GET(self):
        url = urlsplit(self.path)
        query = parse_qs(url.query)
        if (url.path != '/v1/forecast' or query.get('latitude') != ['46.36'] or query.get('longitude') != ['14.09']
                or query.get('current') != ['temperature_2m']):
            self.send_error(400)
            return
        body = json.dumps({'current_units': {'temperature_2m': '°C'},
                           'current': {'time': '2026-12-23T08:15', 'temperature_2m': 18.5}}).encode()
        self.send_response(200)
        self.send_header('Content-Type', 'application/json')
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)
        Weather.requests += 1


def process_time(package):
    # /proc/<pid>/stat wraps comm in parentheses; it can contain spaces.
    info = measure.shell(f'pid=$(pidof {package}); cat /proc/$pid/stat /proc/uptime; getconf CLK_TCK')
    stat, uptime, hz = info.splitlines()
    fields = stat.rsplit(')', 1)[1].split()
    return (stat.split()[0], fields[19]), (int(fields[11]) + int(fields[12])) / int(hz), float(uptime.split()[0])


class HostGPU:
    """Optional whole-board samples, never guest device or per-app energy."""
    def __init__(self, sensor):
        self.sensor = sensor
        self.power = next(sensor.glob('hwmon/hwmon*/power1_average'), None) if sensor else None
        self.temp = next(sensor.glob('hwmon/hwmon*/temp1_input'), None) if sensor else None
        self.busy = []
        self.watts = []
        self.temps = []

    def sample(self):
        if self.sensor:
            self.busy.append(int((self.sensor / 'gpu_busy_percent').read_text()))
        if self.power:
            self.watts.append((time.monotonic(), int(self.power.read_text()) / 1e6))
        if self.temp:
            self.temps.append(int(self.temp.read_text()) / 1000)

    def finish(self):
        if not self.busy:
            return {}
        stats = dict(host_gpu_busy_pct=round(sum(self.busy) / len(self.busy), 2), host_samples=len(self.busy))
        if len(self.watts) > 1:
            # Integrate over the actual sample span, not the requested gesture duration.
            seconds = self.watts[-1][0] - self.watts[0][0]
            joules = sum((b-a) * (u+v) * .5 for (a, u), (b, v) in pairwise(self.watts))
            stats.update(host_gpu_watts=round(joules / seconds, 2), host_gpu_joules_est=round(joules, 2),
                         host_sample_s=round(seconds, 3))
        if self.temps:
            stats.update(host_gpu_start_c=self.temps[0], host_gpu_peak_c=max(self.temps), host_gpu_end_c=self.temps[-1])
        return stats


def scroll(package, layer, period):
    args = measure.args
    meter = HostGPU(args.host_gpu)

    app, cpu, start = process_time(package)
    command = f'CLASSPATH=/data/local/tmp/pulse.jar app_process /system/bin Pulse 1050 850 370 scroll {args.scroll_seconds}'
    stats = measure.presentations(command, layer, period, args.scroll_seconds, meter.sample)
    current, total, stop = process_time(package)
    if current != app or total < cpu or stop <= start:
        raise RuntimeError('application restarted or CPU counter reset')
    stats['cpu_pct_one_core'] = round(100 * (total - cpu) / (stop - start), 2)
    stats.update(meter.finish())
    return stats


def compare(work, component, adb, run):
    native = component == APPS[0]
    package = component.split('/')[0]
    shell = measure.shell

    def screen(action):
        shell(f'{action}; uiautomator dump /dev/tty >/dev/null')
        pixels = subprocess.check_output([*adb, 'exec-out', 'screencap', '-p'], timeout=10)
        if not pixels.startswith(b'\x89PNG'):
            raise RuntimeError('no screenshot')
        return pixels

    def save(label, pixels):
        (work / f'{package}-{run}-{label}.png').write_bytes(pixels)

    if shell(f'pm clear {package}').strip() != 'Success':
        raise RuntimeError(package)
    launch = shell(f'cat /proc/uptime; am start -W -n {component}')
    if 'LaunchState: COLD' not in launch:
        raise RuntimeError(launch)
    home = screen('true')
    save('places', home)
    layer, period, initial = measure.surface(component)
    sample = dict(activity_ms=int(re.search(r'TotalTime: (\d+)', launch)[1]),
                  first_buffer_ms=round(initial[0] / 1e6 - float(launch.split()[0]) * 1000),
                  home_pss_kib=measure.pss_kib(package))
    if measure.args.scroll_seconds:
        sample.update(scroll(package, layer, period))
        moved = screen('true')
    else:
        moved = screen('input swipe 370 1200 370 320 420')
    save('scroll', moved)
    _, frames = measure.timings(layer)
    if moved == home or len([t for t in frames if t > initial[-1]]) < 3:
        raise RuntimeError('list did not scroll')
    screen('input swipe 370 330 370 1260 350')
    # First buffer may be press feedback. Other checkpoints verify the outcome.
    before = measure.timings(layer)[1][-1]
    start = int(shell('CLASSPATH=/data/local/tmp/pulse.jar app_process /system/bin Pulse tap 365 540'))
    detail = screen('true')
    save('detail', detail)
    refresh, frames = measure.timings(layer)
    if refresh != period or not any(t > max(start, before) for t in frames):
        raise RuntimeError('no matching detail frame')
    sample['tap_buffer_ms'] = round((next(t for t in frames if t > max(start, before)) - start) / 1e6, 2)
    requests = Weather.requests
    forecast = screen('input tap 375 834')
    save('forecast', forecast)
    if Weather.requests != requests + 1 or forecast == detail:
        raise RuntimeError('expected one local forecast request and a changed screen')
    screen('input tap 375 710')
    screen('input tap 330 405' if native else 'input tap 330 310')
    screen('input text Beacon; input tap 635 406' if native else 'input text Beacon; input keyevent BACK')
    saved = screen('input tap 375 1070' if native else 'input tap 375 863')
    save('saved', saved)
    sample['saved_pss_kib'] = measure.pss_kib(package)
    shell(f'am force-stop {package}')
    # Inspect committed state after process death, not a transient success message.
    db = 'rattle.db' if native else 'trips.db'
    path = work / f'{package}.db'
    subprocess.run([*adb, 'pull', f'/data/user/0/{package}/databases/{db}', path], check=True, timeout=12)
    with sqlite3.connect(path.as_uri() + '?mode=ro', uri=True) as conn:
        if native:
            rows = conn.execute('select bucket,payload from records').fetchall()
            if rows != [(0, struct.pack('<I6sIIB', 6, b'Beacon', 0, 3, 0))]:
                raise RuntimeError(f'wrong Rattle record: {rows}')
        elif conn.execute('select title, place, days, note, visited from trips').fetchall() != [('Beacon', 0, 3, '', 0)]:
            raise RuntimeError('wrong Compose record')
    return sample


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('serial')
    parser.add_argument('work', type=Path)
    parser.add_argument('--runs', type=int, default=3)
    parser.add_argument('--scroll-seconds', type=int, help='odd number of full vertical passes, one per second')
    parser.add_argument('--host-gpu', type=Path, help='optional Linux host DRM device directory, not Android GPU data')
    args = parser.parse_args()
    measure.args = args
    if args.scroll_seconds is not None and args.scroll_seconds not in range(1, 600, 2):
        parser.error('use an odd number of seconds from 1 to 599')
    if args.host_gpu and (not args.scroll_seconds or not (args.host_gpu / 'gpu_busy_percent').is_file()):
        parser.error('--host-gpu needs --scroll-seconds and a device with gpu_busy_percent')
    if not re.fullmatch(r'emulator-\d+', args.serial) or args.runs < 1:
        parser.error('use a disposable emulator and a positive run count')
    shell = measure.shell
    if shell('id -u; getprop ro.build.version.sdk; getprop ro.product.cpu.abi; wm size; wm density').split() != [
            '0', '30', 'x86_64', 'Physical', 'size:', '750x1500', 'Physical', 'density:', '320']:
        parser.error('use adb root on API 30 x86-64 at 750x1500, 320 dpi')
    work = args.work.resolve()
    adb = ['adb', '-s', args.serial]
    apks = [work / 'examples/atlas/build/atlas-x86_64-release.apk',
            work / 'ports/android/bench/atlasCompose/build/outputs/apk/release/atlasCompose-release.apk']
    samples = {app: [] for app in APPS}
    with ExitStack() as cleanup:
        server = cleanup.enter_context(HTTPServer(('127.0.0.1', PORT), Weather))
        Thread(target=server.serve_forever, daemon=True).start()
        cleanup.callback(server.shutdown)
        address = f'tcp:{PORT}'
        subprocess.run([*adb, 'reverse', '--no-rebind', address, address], check=True)
        cleanup.callback(subprocess.run, [*adb, 'reverse', '--remove', address])
        for app, apk in zip(APPS, apks):
            pkg = app.split('/')[0]
            if f'package:{pkg}' in shell(f'pm list packages {pkg}').splitlines():
                parser.error(f'{pkg} is already installed; refusing to clear it')
            subprocess.run([*adb, 'install', '--no-incremental', apk], check=True, timeout=45)
            cleanup.callback(subprocess.run, [*adb, 'uninstall', pkg])
        for i in range(args.runs):
            for app in APPS[::1 if i % 2 == 0 else -1]:
                row = compare(work, app, adb, i)
                print(json.dumps(dict(app=app, run=i, **row)), flush=True)
                samples[app].append(row)
        for app, rows in samples.items():
            print(json.dumps(dict(app=app, median={k: median(row[k] for row in rows) for k in rows[0]})))


if __name__ == '__main__':
    main()
