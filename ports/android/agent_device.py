# SPDX-License-Identifier: Apache-2.0
"""Opt-in ADB client. No device access from the semantic server or MCP."""

import hashlib
import json
from pathlib import Path
import re
import secrets
import shlex
import subprocess
import tempfile
import xml.etree.ElementTree as ET

import app_files


def shell(adb, command):
    return subprocess.check_output([*adb, 'shell', command], timeout=20).decode().strip()


def receipt(serial, package):
    key = hashlib.sha256(f'{serial}:{package}'.encode()).hexdigest()
    return Path('build') / f'run-{key}.json'


def launch_inputs(adb, package, build):
    # Capture the device clock after stopping the old process, before launch:
    # initialization can fail before ActivityManager returns a PID.
    since = shell(adb, f'am force-stop {package} && date +%s.%N')
    digest, sources = build
    return dict(since=since, apk=digest, sources={Path(p).as_posix(): h.hex() for p, h in sources})


def record(adb, package, build):
    data = launch_inputs(adb, package, build)
    with tempfile.TemporaryDirectory(dir='build') as folder:
        tmp = Path(folder) / 'receipt'
        tmp.write_text(json.dumps(data), encoding='utf-8')
        tmp.replace(receipt(adb[-1], package))


def installed(adb, package):
    match = re.fullmatch(r'package:(/[^\n]+/base\.apk)', shell(adb, f'pm path {package}'))
    if not match:
        raise ValueError('expected one installed debug APK')
    digest = shell(adb, 'sha256sum ' + shlex.quote(match[1])).split()[0]
    return digest


def faults(adb, package, run):
    since = run.get('since') if isinstance(run, dict) else None
    if not isinstance(since, str) or not re.fullmatch(r'\d+\.\d+', since):
        raise ValueError('missing launch time')
    digest = installed(adb, package)
    if digest != run.get('apk'):
        raise ValueError('installed APK changed; relaunch from this checkout')
    packages = shell(adb, f'pm list packages -U {package}')
    uid = re.search(rf'^package:{re.escape(package)} uid:(\d+)$', packages, re.M)
    if not uid:
        raise ValueError('cannot isolate debug package logs')
    # API 30 prints numeric UIDs with -v uid but has no --uid filter.
    # Match the entire log header on device; never fetch other apps' payloads.
    header = f'^[[:space:]]*[0-9.]+ +{uid[1]} +[0-9]+ +[0-9]+ F Rattle *:'
    log = shell(adb, f"set -o pipefail; logcat -d -v epoch,uid -T {since} 'Rattle:F' '*:S' | "
                     f"sed -n -E '/{header}/p'")
    sources = run['sources']
    locations = []
    unresolved = 0
    for line in log.splitlines():
        if not re.search(r'\bF Rattle\s*:', line):
            continue
        hit = re.search(r'panicked at (?:/app/)?(.+?\.(?:rt|rs)):(\d+)(?::(\d+))?:?$', line)
        if hit and hit[1] in sources and int(hit[2]) > 0:
            locations.append(dict(at=f'{hit[1]}:{hit[2]}', column=int(hit[3]) if hit[3] else None,
                                  source_sha256=sources[hit[1]]))
        else:
            unresolved += 1
    # Only resolve the newest site. One compiler launch, even after a crash loop.
    report = dict(package=package, apk_sha256=digest, locations=locations[-8:], mapped=len(locations),
                  unmapped=unresolved, scope='retained Rattle fatal logs since debug launch')
    return report


def errors(adb, package, server):
    path = receipt(adb[-1], package)
    if not path.is_file():
        raise ValueError('launch this debug build with rattle run android first (not --hot)')
    run = json.loads(path.read_bytes())
    if not isinstance(run, dict) or not isinstance(run.get('sources'), dict):
        raise ValueError('invalid launch receipt')
    def check_sources():
        with tempfile.TemporaryDirectory() as directory:
            current = app_files.Sources(Path(directory) / 'app')
            current.capture(Path.cwd())
            sources = {Path(p).as_posix(): h.hex() for p, h in current.snapshot()}
        if sources != run.get('sources') or json.loads(path.read_bytes()) != run:
            raise ValueError('stale debug build; run again before locating errors')
        return sources

    check_sources()
    report = faults(adb, package, run)
    locations = report['locations']
    if locations:
        params = dict(at=locations[-1]['at'], unit='app', limit=4)
        output = subprocess.check_output([*server, 'search', '--workspace', Path.cwd(), '--params', json.dumps(params)],
                                         timeout=30)
        result = json.loads(output)
        check_sources()
        report.update(snapshot=result['snapshot'], latest_candidates=[dict(id=row['id'], path=row['path'])
                                                                     for row in result['results']])
    return report


class ScreenUnavailable(ValueError):
    pass


def foreground(adb, package):
    focus = shell(adb, 'dumpsys window | grep mCurrentFocus; :')
    if len(focus.splitlines()) != 1 or not re.search(r'\s' + re.escape(package) + r'/', focus):
        raise ScreenUnavailable('debug application is not in the foreground')
    pid = shell(adb, f'pidof {package}; :')
    if not pid.isdecimal():
        raise ScreenUnavailable('expected one foreground process')
    return pid


def observe(adb, package):
    pid = foreground(adb, package)
    tmp = '/data/local/tmp/rattle-' + secrets.token_hex(16) + '.xml'
    xml = shell(adb, f'umask 077; uiautomator dump {tmp} >/dev/null && cat {tmp}; rm -f {tmp}')
    try:
        tree = ET.fromstring(xml)
    except ET.ParseError:
        raise ScreenUnavailable('no Android accessibility tree; retry on a stable screen') from None
    nodes = []
    for item in tree.iter('node'):
        if item.get('package') != package:
            raise ValueError('another window is visible; refusing device access')
        if item.get('password') == 'true':
            continue
        label = item.get('content-desc') or item.get('text')
        if not label:
            continue
        bounds = re.fullmatch(r'\[(\d+),(\d+)\]\[(\d+),(\d+)\]', item.get('bounds', ''))
        if not bounds:
            continue
        flags = [key for key in ('clickable', 'checked', 'selected', 'focused') if item.get(key) == 'true']
        nodes.append(dict(id=len(nodes), role=item.get('class', '').split('.')[-1], label=label,
                          bounds=list(map(int, bounds.groups())), flags=flags, enabled=item.get('enabled') == 'true'))
    if foreground(adb, package) != pid:
        raise ScreenUnavailable('foreground process changed during observation')
    key = json.dumps([adb[-1], package, pid, xml]).encode()
    return dict(package=package, state=hashlib.sha256(key).hexdigest(), nodes=nodes)


def send(adb, view, action, node_id=None):
    if action == 'back':
        command = 'input keyevent BACK'
    else:
        if not 0 <= node_id < len(view['nodes']):
            raise ValueError('unknown UI node')
        node = view['nodes'][node_id]
        x, y, right, bottom = node['bounds']
        if 'clickable' not in node['flags'] or not node['enabled'] or x >= right or y >= bottom:
            raise ValueError('not an enabled tap target')
        command = f'input tap {(x + right) // 2} {(y + bottom) // 2}'
    shell(adb, command)


def run(adb, package, args, server):
    if args.action == 'errors':
        return errors(adb, package, server)
    view = observe(adb, package)
    if args.action == 'state':
        return view
    if args.state != view['state']:
        raise ValueError('stale UI state; observe the screen again')
    send(adb, view, args.action, getattr(args, 'node', None))
    return dict(package=package, input_sent=args.action, previous_state=args.state)
