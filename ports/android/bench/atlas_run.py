# SPDX-License-Identifier: Apache-2.0
"""Run staged Atlas apps on a disposable rooted API 30 emulator. Never touches production IDs."""
import argparse
from contextlib import ExitStack
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import re
import sqlite3
import struct
from statistics import median
import subprocess
from threading import Thread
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
    args = parser.parse_args()
    measure.args = args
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
