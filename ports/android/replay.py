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
import exploration
import observation
from plan_client import Refused, approve, canonical, materialize, read_input, require


def request(raw, *, exploring=False):
    if raw == '-':
        raw = sys.stdin.buffer.read(1048577).decode('utf-8')
    require(len(raw.encode()) <= 1048576, 'scenario exceeds 1 MiB')
    data = json.loads(raw)
    if exploring:
        return {'explore': exploration.options(data)}
    require(isinstance(data, dict) and not data.keys() - {'steps', 'infer', 'reproduction', 'edit', 'alternatives', 'audit'},
            'expected steps and optionally infer, audit or reproduction + edit/alternatives')
    steps = data.get('steps')
    require(isinstance(steps, list) and 1 <= len(steps) <= 32, 'expected 1–32 steps')
    for i, step in enumerate(steps):
        require(isinstance(step, dict) and len(step) == 1, 'each step needs exactly one action')
        key, value = next(iter(step.items()))
        require((key in ('expect', 'tap') and isinstance(value, str) and 0 < len(value.encode()) <= 1024)
                or (key in ('back', 'expect_screen') and value is True)
                or (key == 'expect_change' and value is True and i and 'tap' in steps[i-1])
                or (key == 'expect_state' and isinstance(value, str) and re.fullmatch('[0-9a-f]{64}', value)),
                'invalid tap, back or expectation')
    require(next(iter(steps[-1])).startswith('expect'), 'end the scenario with an expectation')
    if 'audit' in data:
        observation.validate(data['audit'], steps)
    require(type(data.get('infer', False)) is bool, 'expected boolean infer')
    if 'alternatives' in data:
        choices = data['alternatives']
        require('edit' not in data and isinstance(choices, list) and 1 <= len(choices) <= 4, 'use 1–4 alternatives or one edit')
        names = set()
        for choice in choices:
            require(isinstance(choice, dict) and choice.keys() == {'name', 'edit'} and isinstance(choice['name'], str)
                    and 0 < len(choice['name'].strip()) <= 80 and choice['name'] not in names, 'expected unique named edits')
            names.add(choice['name'])
    if data.keys() & {'edit', 'reproduction', 'alternatives'}:
        require(not data.get('infer') and isinstance(data.get('reproduction'), str)
                and re.fullmatch('[0-9a-f]{64}', data['reproduction']), 'supply the reproduction ID and edit request together')
        snapshot = None
        for entry in data.get('alternatives', [data]):
            edit = entry.get('edit')
            require(isinstance(edit, dict) and isinstance(edit.get('snapshot'), str)
                    and not edit.keys() - {'snapshot', 'changes', 'plan_id', 'constraints'}
                    and isinstance(edit.get('changes'), list), 'expected a structural edit request')
            require(snapshot is None or snapshot == edit['snapshot'], 'edits must share one snapshot')
            snapshot = edit['snapshot']
            policy = edit.get('constraints', {})
            require(isinstance(policy, dict) and policy.get('preserve_api', True) is True, 'replay requires API preservation')
    return data


def fingerprint(value):
    return sha256(canonical(value)).hexdigest()


class EditError(ValueError):
    pass


def query(server, operation, **params):
    proc = subprocess.run([*server, operation, '--workspace', Path.cwd(), '--params', '-'],
                          input=canonical(params), stdout=subprocess.PIPE, timeout=90)
    if not proc.stdout:
        proc.check_returncode()
    answer = json.loads(proc.stdout)
    if proc.returncode or 'error' in answer:
        failure = EditError if operation == 'edit' else ValueError
        raise failure(answer.get('error', f'{operation} failed'))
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
    def locate(**selector):
        hits = query(server, 'search', snapshot=snapshot, unit='app', limit=4, **selector)
        if hits['total'] != 1:
            return dict(selector=selector, total=hits['total'], candidates=hits['results'])
        return query(server, 'context', snapshot=snapshot, unit='app', intent='debug', max_bytes=4096, **selector)

    label = result.get('last_tap')
    ui = locate(ui=label) if label else None
    if not result['faults']['locations']:
        return ui
    fault = locate(at=result['faults']['locations'][-1]['at'])
    if not ui or 'id' not in ui or 'id' not in fault:
        return fault
    # Join the fatal location and possible handler by snapshot-bound IDs only.
    parents = {}
    names = {ui['id']: ui['path']}
    for row in ui['context']:
        if row.get('via') in ('calls', 'call_path') and row.get('evidence') == 'compiler':
            parents[row['id']] = row.get('from', ui['id'])
            names[row['id']] = row['path']
    route = []
    current = fault['id']
    while current in names:
        route.append(dict(id=current, path=names[current]))
        if current == ui['id']:
            fault['static_path'] = list(reversed(route))
            break
        current = parents[current]
    fault['handler'] = dict(path=ui['path'], evidence='candidate', truncated=ui['truncated'])
    return fault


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


def exercise(adb, package, steps, checkpoint):
    trace = []
    result = dict(trace=trace, status='passed')
    previous = guarded = None
    for i, step in enumerate(steps):
        action, value = next(iter(step.items()))
        try:
            # A generated state assertion and its tap share one fresh observation.
            view = guarded if guarded is not None and action == 'tap' else device.observe(adb, package)
        except device.ScreenUnavailable:
            return result | dict(status='screen_unavailable', step=i)
        guarded = None
        nodes = view['nodes']
        if not nodes:
            return result | dict(status='screen_unavailable', step=i)
        if checkpoint(i, nodes) and action in ('tap', 'back', 'expect_state'):
            # Two captures and meminfo can outlive a transition. Do not send
            # input against coordinates observed before that pause.
            require(device.observe(adb, package)['state'] == view['state'], 'UI changed during audit')
        trace.append(fingerprint(nodes))
        if action == 'expect_screen':
            continue
        if action in ('expect_state', 'expect_change'):
            state = exploration.identity(nodes)
            if action == 'expect_state' and state != value:
                return result | dict(status='state_mismatch', step=i, observed=state)
            if action == 'expect_change' and state == previous:
                return result | dict(status='no_observable_change', step=i)
            guarded = view
            continue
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
            previous = exploration.identity(nodes)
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


def prepare(abi, config, root, check):
    name, _, version, features = config
    package = 'org.oxura.rattle.replay.p' + secrets.token_hex(12)
    output = root.parent / 'trial.apk'
    llvm = apk.arm64.OUT / 'llvm/rattle-arm64' if abi == apk.X64 else None
    with apk.debug_session(True, single=True) as signer:
        build = apk.build(root / 'main.rt', name, package, version=version, features=features,
                          activity=True, abi=abi, llvm=llvm, cache=True, debug_signer=signer, output=output)
    tests = test(root)
    check(build[1])
    return package, features, output, build, tests


def trial(adb, prepared, steps, audit=None):
    package, features, output, build, tests = prepared
    # No -r, no pm clear, no user package. Only remove an install we own.
    require(not device.shell(adb, f'pm list packages {package}'), 'temporary application ID already in use')
    subprocess.run([*adb, 'install', '--no-incremental', output], check=True, timeout=120, stdout=sys.stderr)
    try:
        require(device.installed(adb, package) == build[0], 'unexpected installed APK')
        run = device.launch_inputs(adb, package, build)
        launch = device.shell(adb, f'am start -W -n {package}/{apk.activity_class(features)}')
        require('Status: ok' in launch.splitlines(), 'Android did not confirm the activity launch')
        latest = []
        sample = ({}, [])

        def checkpoint(index, nodes):
            nonlocal latest, sample
            latest = nodes
            if audit is not None and index == audit.get('step', 0):
                sample = observation.sample(adb, package, nodes, launch, index)
                return True
            return False

        result = exercise(adb, package, steps, checkpoint)
        symptoms = device.faults(adb, package, run)
        if symptoms['mapped'] or symptoms['unmapped']:
            result.update(status='runtime_error', step=result.get('step', len(steps)-1))
        trace = result.pop('trace')
        result.update(tests=tests, faults=symptoms, observations=len(trace), trace_sha256=fingerprint(trace))
        if audit is not None:
            result['sample'] = sample[0] or None
        return result, latest, sample
    finally:
        require(device.installed(adb, package) == build[0], 'unexpected APK; refusing uninstall')
        subprocess.run([*adb, 'uninstall', package], check=True, stdout=sys.stderr, timeout=45)


def run(adb, abi, config, manifest, params, server):
    steps = params.get('steps')
    choices = params.get('alternatives')
    edit = choices[0]['edit'] if choices else params.get('edit')
    audit = params.get('audit')
    if 'explore' in params and not params['explore']['only']:
        require(not config[3] - {'accessibility', 'sqlite', 'haptics', 'rich_text'},
                'external capabilities: restrict exploration with an explicit only list')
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

        def check(built=None, expected=original):
            if built is not None:
                require({Path(p).as_posix(): h.hex() for p, h in built} == expected, 'APK input mismatch')
            require(Path('rattle.toml').read_bytes() == manifest, 'manifest changed during replay')
            with TemporaryDirectory(dir=work) as tmp:
                current = app_files.Sources(Path(tmp) / 'app')
                current.capture(Path.cwd())
                require(current.snapshot() == root.snapshot(), 'project changed during replay')
            query(server, 'diagnostics', snapshot=snapshot, limit=1)

        check()
        prepared = prepare(abi, config, root.folder, check)
        result = dict(snapshot=snapshot, abi=abi, applied=False)
        if 'explore' in params:
            def probe(path):
                return trial(adb, prepared, path)[:2]

            graph = exploration.explore(params['explore'], probe, lambda r: diagnose(server, snapshot, r))
            check()
            return result | graph | dict(tests=prepared[-1], apk_sha256=prepared[3][0])

        before, _, reference = trial(adb, prepared, steps, audit)
        require(before['status'] != 'screen_unavailable', 'lost foreground or accessibility; no confirmed Rattle failure')
        check()
        key = fingerprint([snapshot, original, steps, audit, before['trace_sha256'], before['status'], before.get('step'),
                           before['faults']['locations'], before['tests']])
        require(not edit or key == params['reproduction'], 'stale reproduction: scenario, inputs or observation changed')
        result.update(reproduction=key, baseline=before)
        if before['status'] == 'passed':
            result['status'] = 'passed' if before['tests'] in ('absent', 'passed') else 'tests_not_passed'
            if not choices:
                return result
        else:
            context = diagnose(server, snapshot, before)
            result.update(status='reproduced', context=context)
            if params.get('infer') and not before.get('truncated'):
                edit = infer(steps, before, context)
        if not edit:
            return result

        def evaluate(request):
            # Every candidate starts with the original tree, never the last winner.
            receipt = query(server, 'edit', **request)
            if receipt['status'] != 'ready':
                return dict(status='blocked', reasons=receipt['reasons'])
            with TemporaryDirectory(dir=work) as folder:
                candidate = app_files.Sources(Path(folder) / 'app')
                candidate.capture(Path.cwd())
                require(candidate.snapshot() == root.snapshot(), 'project changed before candidate')
                (candidate.folder / 'rattle.toml').write_bytes(manifest)
                pinned = stage(server, candidate.folder, request, receipt)
                expected = original.copy()
                for entry in receipt['provenance']['files']:
                    if 'after_sha256' in entry:
                        expected[entry['file']] = entry['after_sha256']
                require(expected != original, 'empty candidate')
                try:
                    build = prepare(abi, config, candidate.folder, lambda files: check(files, expected))
                except subprocess.CalledProcessError as error:
                    # Native lowering can reject an otherwise valid edit. No
                    # device error is caught here; the other edits stay runnable.
                    return dict(status='build_failed', candidate_id=receipt['candidate'],
                                tool=Path(error.cmd[0]).name, exit_code=error.returncode)
                after, _, sample = trial(adb, build, steps, audit)
            passed = after['status'] == 'passed' and after['tests'] in ('absent', 'passed')
            if audit is not None:
                after['comparison'] = observation.compare(reference, sample, audit)
                passed &= after['comparison']['status'] in ('observed', 'within_budget')
            return dict(status='candidate_passed' if passed else 'candidate_failed', candidate=after,
                        proposal=request | dict(plan_id=pinned), candidate_id=receipt['candidate'],
                        constraints=receipt['constraints'], contracts=receipt['preview']['contracts'],
                        tests=[impact['tests'] for impact in receipt['impact']])

        if choices:
            answers = []
            for entry in choices:
                try:
                    answer = evaluate(entry['edit'])
                except (Refused, EditError) as error:
                    answer = dict(status='blocked', reasons=[str(error)])
                check()
                answers.append(dict(name=entry['name'], **answer))
            return result | dict(status='compared', alternatives=answers,
                                 eligible=[a['name'] for a in answers if a['status'] == 'candidate_passed'])
        answer = evaluate(edit)
        check()
        return result | answer
