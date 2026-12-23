# SPDX-License-Identifier: Apache-2.0
"""Run an immutable UI scenario on clean installs. This client never writes the app."""

import json
from hashlib import sha256
from pathlib import Path
import re
import secrets
import subprocess
import sys
from tempfile import TemporaryDirectory, gettempdir

import agent_device as device
import apk
import app_files
from plan_client import approve, canonical, materialize, read_input, require


def request(raw):
    if raw == '-':
        raw = sys.stdin.buffer.read(1048577).decode('utf-8')
    require(len(raw.encode()) <= 1048576, 'scenario exceeds 1 MiB')
    data = json.loads(raw)
    require(isinstance(data, dict) and not data.keys() - {'steps', 'infer', 'reproduction', 'edit'},
            'expected steps and optionally infer or reproduction + edit')
    steps = data.get('steps')
    require(isinstance(steps, list) and 1 <= len(steps) <= 32, 'expected 1–32 steps')
    for step in steps:
        require(isinstance(step, dict) and len(step) == 1, 'each step needs exactly one action')
        key, value = next(iter(step.items()))
        require((key in ('expect', 'tap') and isinstance(value, str) and 0 < len(value.encode()) <= 1024)
                or (key == 'back' and value is True), 'expected an exact tap/expect label or back: true')
    require('expect' in steps[-1], 'end the scenario with an expectation')
    require(type(data.get('infer', False)) is bool, 'expected boolean infer')
    if 'edit' in data or 'reproduction' in data:
        edit = data.get('edit')
        require(not data.get('infer') and isinstance(edit, dict) and isinstance(edit.get('snapshot'), str)
                and not edit.keys() - {'snapshot', 'changes', 'plan_id', 'constraints'}
                and isinstance(edit.get('changes'), list) and isinstance(data.get('reproduction'), str)
                and re.fullmatch('[0-9a-f]{64}', data['reproduction']), 'supply the reproduction ID and edit request together')
        policy = edit.get('constraints', {})
        require(isinstance(policy, dict) and policy.get('preserve_api', True) is True, 'replay requires API preservation')
    return data


def fingerprint(value):
    return sha256(canonical(value)).hexdigest()


def query(server, operation, **params):
    proc = subprocess.run([*server, operation, '--workspace', Path.cwd(), '--params', '-'],
                          input=canonical(params), stdout=subprocess.PIPE, timeout=90)
    if not proc.stdout:
        proc.check_returncode()
    answer = json.loads(proc.stdout)
    if proc.returncode or 'error' in answer:
        raise ValueError(answer.get('error', f'{operation} failed'))
    return answer


def stage(server, root, edit, receipt):
    # Never consume paths, coordinates or receipts from the scenario. The
    # trusted server must regenerate the entire plan under its pinned ID.
    pinned = approve(edit, receipt)
    replay = query(server, 'edit', **(edit | {'plan_id': pinned}))
    require(approve(edit, replay) == pinned, 'edit replay changed')
    files = replay['provenance']['files']
    changes = {}
    for node in replay['plan']['edits']:
        changes.setdefault(node['file'], []).append(node)
    require(set(changes) == {f['file'] for f in files if 'after_sha256' in f}, 'invalid output set')
    # A proposed fix must not edit or bypass the regression suite.
    if (root / 'test.rt').is_file():
        page = query(server, 'search', snapshot=edit['snapshot'], unit='app_test', map=True, limit=200)
        require(not page['truncated'] and not any(f['file'] in changes for f in page['results']), 'test inputs are protected')
    for entry in files:
        name = entry['file']
        if name not in changes:
            read_input(Path.cwd(), entry)
            continue
        path = root / name
        require(path.is_relative_to(root) and path.resolve() == path and path.is_file(), 'output is not a captured source')
        path.write_bytes(materialize(root, entry, changes[name]))
    return pinned


def diagnose(server, snapshot, result):
    if result['faults']['locations']:
        selector = dict(at=result['faults']['locations'][-1]['at'])
    elif result.get('last_tap'):
        selector = dict(ui=result['last_tap'])
    else:
        return None
    hits = query(server, 'search', snapshot=snapshot, unit='app', limit=4, **selector)
    if hits['total'] != 1:
        return dict(selector=selector, total=hits['total'], candidates=hits['results'])
    return query(server, 'context', snapshot=snapshot, unit='app', intent='debug', max_bytes=4096, **selector)


def infer(steps, failure, context):
    """Hypothesis only: one changed integer, one typed field step of the observed magnitude."""
    i = failure['step']
    if (failure['status'] != 'mismatch' or i < 2 or 'expect' not in steps[i-2] or 'tap' not in steps[i-1]
            or not context or context.get('body') != 'compiler' or context['truncated']):
        return None
    sites = [c for c in context['context'] if c.get('via') == 'field_step']
    if len(sites) != 1:
        return None
    site = sites[0]
    before, expected = steps[i-2]['expect'], steps[i]['expect']
    # Keep all punctuation, units and other fields fixed. Never guess which
    # of two similar labels is the counter, or change direction or a guard.
    candidates = []
    for match in re.finditer('[0-9]+', before):
        left, right = before[:match.start()], before[match.end():]
        pattern = re.compile(re.escape(left) + r'([0-9]{1,20})' + re.escape(right))
        wanted = pattern.fullmatch(expected)
        if not wanted or len(match[0]) > 20:
            continue
        observed = [m for label in failure['labels'] if (m := pattern.fullmatch(label))]
        if len(observed) == 1:
            delta = int(observed[0][1]) - int(match[0])
            target = int(wanted[1]) - int(match[0])
            if delta * target > 0 and abs(delta) != abs(target) and str(abs(delta)) == site['expected']:
                candidates.append(str(abs(target)))
    if len(candidates) != 1:
        return None
    return dict(snapshot=context['snapshot'], changes=[dict(target=context['id'], part='expression',
                expression=site['expression'], expected=site['expected'], text=candidates[0])])


def exercise(adb, package, steps):
    trace = []
    result = dict(trace=trace, status='passed')
    for i, step in enumerate(steps):
        action, value = next(iter(step.items()))
        try:
            view = device.observe(adb, package)
        except device.ScreenUnavailable:
            return result | dict(status='screen_unavailable', step=i)
        nodes = view['nodes']
        if not nodes:
            return result | dict(status='screen_unavailable', step=i)
        trace.append(fingerprint(nodes))
        if action == 'expect':
            if not any(node['label'] == value for node in nodes):
                labels = [node['label'] for node in nodes]
                return result | dict(status='mismatch', step=i, expected=value,
                                     labels=[x[:256] for x in labels[:24]],
                                     truncated=len(labels) > 24 or any(len(x) > 256 for x in labels))
            continue
        selected = None
        if action == 'tap':
            result['last_tap'] = value
            hits = [n for n in nodes if n['label'] == value and 'clickable' in n['flags'] and n['enabled']]
            if len(hits) != 1:
                return result | dict(status='ambiguous_tap' if hits else 'missing_tap', step=i)
            selected = hits[0]['id']
        # Resolve and send in this observation, not by a recorded coordinate.
        device.send(adb, view, action, selected)
    return result


def test(root):
    if not (root / 'test.rt').is_file():
        return 'absent'
    if not sys.platform.startswith('linux'):
        return 'unsupported'
    proc = subprocess.run([sys.executable, '-ISB', apk.ROOT / 'rattle', 'test'], cwd=root,
                          stdout=sys.stderr, timeout=120)
    return 'passed' if not proc.returncode else 'failed'


def trial(adb, abi, config, root, steps, check):
    name, _, version, features = config
    package = 'org.oxura.rattle.replay.p' + secrets.token_hex(12)
    output = root.parent / 'trial.apk'
    llvm = apk.arm64.OUT / 'llvm/rattle-arm64' if abi == apk.X64 else None
    with apk.debug_session(True, single=True) as signer:
        build = apk.build(root / 'main.rt', name, package, version=version, features=features,
                          activity=True, abi=abi, llvm=llvm, cache=True, debug_signer=signer, output=output)
    tests = test(root)
    check(build[1])
    # No -r, no pm clear, no user package. Only remove an install we own.
    require(not device.shell(adb, f'pm list packages {package}'), 'temporary application ID already in use')
    subprocess.run([*adb, 'install', '--no-incremental', output], check=True, timeout=120, stdout=sys.stderr)
    try:
        require(device.installed(adb, package) == build[0], 'unexpected installed APK')
        run = device.launch_inputs(adb, package, build)
        launch = device.shell(adb, f'am start -W -n {package}/{apk.activity_class(features)}')
        require('Status: ok' in launch.splitlines(), 'Android did not confirm the activity launch')
        result = exercise(adb, package, steps)
        symptoms = device.faults(adb, package, run)
        if symptoms['mapped'] or symptoms['unmapped']:
            result.update(status='runtime_error', step=result.get('step', len(steps)-1))
        elif result['status'] == 'screen_unavailable':
            raise ValueError('lost foreground or accessibility; no confirmed Rattle failure')
        trace = result.pop('trace')
        result.update(tests=tests, faults=symptoms, observations=len(trace), trace_sha256=fingerprint(trace))
        return result
    finally:
        require(device.installed(adb, package) == build[0], 'unexpected APK; refusing uninstall')
        subprocess.run([*adb, 'uninstall', package], check=True, stdout=sys.stderr, timeout=45)


def run(adb, abi, config, manifest, params, server):
    steps = params['steps']
    edit = params.get('edit')
    options = {'snapshot': edit['snapshot']} if edit else {}
    base = query(server, 'diagnostics', limit=1, **options)
    require(base['status'] == 'checked' and base['total'] == 0, 'fix project diagnostics before replay')
    snapshot = base['snapshot']
    require(not Path('BUILD.bazel').exists(), 'replay requires a standalone Android application')
    require(not Path(gettempdir()).resolve().is_relative_to(Path.cwd()), 'choose a temporary directory outside the app')
    # Pin the transport so a reconnect under this serial cannot receive input.
    devices = subprocess.check_output([adb[0], 'devices', '-l'], text=True, timeout=10)
    ids = [m[1] for row in devices.splitlines() if (m := re.fullmatch(
        re.escape(adb[-1]) + r'\s+device\s+.*transport_id:(\d+)\s*', row))]
    require(len(ids) == 1, 'expected one authorized ADB transport for this serial')
    lock = apk.OUT / ('replay-' + fingerprint(adb[-1]))
    lock.mkdir(parents=True, exist_ok=True)
    adb = [adb[0], '-t', ids[0]]
    with apk.incremental.lock(lock), TemporaryDirectory(prefix='rattle-replay-') as directory:
        work = Path(directory)
        root = app_files.Sources(work / 'app')
        root.capture(Path.cwd())
        (root.folder / 'rattle.toml').write_bytes(manifest)
        original = {Path(p).as_posix(): h.hex() for p, h in root.snapshot()}
        expected = original.copy()

        def check(built=None):
            if built is not None:
                require({Path(p).as_posix(): h.hex() for p, h in built} == expected, 'APK input mismatch')
            require(Path('rattle.toml').read_bytes() == manifest, 'manifest changed during replay')
            with TemporaryDirectory(dir=work) as tmp:
                current = app_files.Sources(Path(tmp) / 'app')
                current.capture(Path.cwd())
                require(current.snapshot() == root.snapshot(), 'project changed during replay')
            query(server, 'diagnostics', snapshot=snapshot, limit=1)

        check()
        before = trial(adb, abi, config, root.folder, steps, check)
        check()
        key = fingerprint([snapshot, original, steps, before['trace_sha256'], before['status'], before.get('step'),
                           before['faults']['locations'], before['tests']])
        require(not edit or key == params['reproduction'], 'stale reproduction: scenario, inputs or observation changed')
        result = dict(snapshot=snapshot, reproduction=key, abi=abi, applied=False, baseline=before)
        if before['status'] == 'passed':
            return result | dict(status='passed' if before['tests'] in ('absent', 'passed') else 'tests_not_passed')
        context = diagnose(server, snapshot, before)
        result.update(status='reproduced', context=context)
        if params.get('infer') and not before.get('truncated'):
            edit = infer(steps, before, context)
        if not edit:
            return result
        receipt = query(server, 'edit', **edit)
        if receipt['status'] != 'ready':
            return result | dict(status='blocked', reasons=receipt['reasons'])
        pinned = stage(server, root.folder, edit, receipt)
        for entry in receipt['provenance']['files']:
            if 'after_sha256' in entry:
                expected[entry['file']] = entry['after_sha256']
        require(expected != original, 'empty candidate')
        after = trial(adb, abi, config, root.folder, steps, check)
        check()
        passed = after['status'] == 'passed' and after['tests'] in ('absent', 'passed')
        return result | dict(status='candidate_passed' if passed else 'candidate_failed', candidate=after,
                             proposal=edit | dict(plan_id=pinned), candidate_id=receipt['candidate'],
                             constraints=receipt['constraints'], contracts=receipt['preview']['contracts'],
                             tests=[impact['tests'] for impact in receipt['impact']])
