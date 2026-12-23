# SPDX-License-Identifier: Apache-2.0
"""Exercise real edit receipts; add --serial SERIAL to test on a disposable English Android device."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import replay
from plan_client import Refused

SDK = replay.apk.ROOT
SERVER = [SDK / 'lsp/dev.py']


def screen(n):
    return {'expect': f'{n} min, Goal: 30 minutes'}


tap = {'tap': 'Log 5 minutes'}
steps = [screen(0), tap, screen(5), tap, screen(10)]


def rejected(fn, expected):
    try:
        fn()
    except Refused as error:
        assert expected in str(error), error
    else:
        raise AssertionError(f'accepted: {expected}')


def offline(root):
    for invalid in [[tap], [{'back': False}, screen(1)], [tap | screen(1)], steps * 7]:
        rejected(lambda: replay.request(json.dumps(dict(steps=invalid))), '')
    clue = replay.query(SERVER, 'context', ui=tap['tap'], intent='debug', max_bytes=1536)
    assert not clue['truncated'] and clue['path'] == 'app::App::update', clue
    failure = dict(step=2, status='mismatch', labels=[screen(4)['expect']])
    edit = replay.infer(steps, failure, clue)
    assert edit and edit['changes'][0]['expected'] == '4' and edit['changes'][0]['text'] == '5', clue
    for labels in [[], [screen(3)['expect']], [screen(4)['expect']] * 2, ['4 min, Goal: 31 minutes']]:
        assert not replay.infer(steps, failure | dict(labels=labels), clue)
    assert not replay.infer(steps, failure, clue | dict(truncated=True))
    assert not replay.infer(steps, failure, replay.query(SERVER, 'context', ui='Start over', intent='debug'))
    original = (root / 'main.rt').read_bytes()
    receipt = replay.query(SERVER, 'edit', **edit)
    with TemporaryDirectory() as directory:
        clone = replay.app_files.Sources(Path(directory) / 'app')
        clone.capture(root)
        replay.stage(SERVER, clone.folder, edit, receipt)
        assert (clone.folder / 'main.rt').read_bytes() == (SDK / 'examples/reading.rt').read_bytes()
        assert (root / 'main.rt').read_bytes() == original
        rejected(lambda: replay.stage(SERVER, clone.folder, edit, receipt | dict(plan_id='0'*64)), 'checksum')
        # Use an editable test module: main in the real suite expands macros.
        # Replacing this helper would make a failing exit code look successful.
        suite = root / 'test.rt'
        saved = suite.read_bytes()
        helper = root / 'checks.rt'
        try:
            suite.write_text('mod checks; fn main() -> u8 { checks::status() }\n')
            helper.write_text('pub fn status() -> u8 { 1 }\n')
            clone.capture(root)
            info = replay.query(SERVER, 'inspect', target='app_test::checks::status', sites=True)
            body, = [s for s in info['sites']['results'] if s['part'] == 'body']
            change = dict(target=info['entity']['id'], part='body', expected=body['text'], text='{ 0 }')
            bypass = dict(snapshot=info['snapshot'], changes=[change])
            blocked = replay.query(SERVER, 'edit', **bypass)
            rejected(lambda: replay.stage(SERVER, clone.folder, bypass, blocked), 'test inputs are protected')
        finally:
            helper.unlink(missing_ok=True)
            suite.write_bytes(saved)
        (root / 'main.rt').write_bytes(original + b'\n')
        try:
            replay.stage(SERVER, clone.folder, edit, receipt)
        except ValueError as error:
            assert 'stale snapshot' in str(error), error
        else:
            raise AssertionError('accepted stale plan')
        (root / 'main.rt').write_bytes(original)
    print('Passed: constrained inference, ambiguous evidence, exact output, stale and forged plans')


def discovery(root):
    for options in [{'max_actions': 0}, {'depth': 6}, {'only': []}, {'only': ['']}]:
        rejected(lambda: replay.request(json.dumps(options), exploring=True), '')
    edit = dict(snapshot='a', changes=[])
    changes = [dict(name='first', edit=edit), dict(name='second', edit=edit | dict(snapshot='b'))]
    rejected(lambda: replay.request(json.dumps(dict(steps=steps, alternatives=changes, reproduction='0'*64))), 'snapshot')
    rejected(lambda: replay.request(json.dumps(dict(steps=steps, audit=dict(max_changed_tiles=65)))), 'budget')

    # A single pixel changes exactly one cell. Noise, missing metrics and a
    # different viewport are not evidence of a clean visual comparison.
    import struct
    image = struct.pack('<III', 16, 16, 1) + bytes(16 * 16 * 4)
    bounds = [0, 0, 16, 16]
    a = replay.observation.tiles(image, bounds)
    b = replay.observation.tiles(image[:-4] + b'\xff\x00\x00\xff', bounds)
    sample = dict(bounds=bounds, step=1, launch_ms=100, pss_kib=7000)
    baseline = (sample, a)
    diff = replay.observation.compare(baseline, (sample | dict(launch_ms=107), b),
                                      dict(max_changed_tiles=0, max_launch_delta_ms=5))
    assert diff['changed_indices'] == [63] and set(diff['exceeded']) == {'changed_tiles', 'launch_delta_ms'}
    b[63] = None
    noise = replay.observation.compare(baseline, (sample, b), dict(max_changed_tiles=0))
    assert noise['status'] == 'inconclusive' and noise['comparable_tiles'] == 63
    missing = replay.observation.compare(baseline, ({}, []), dict(max_pss_delta_kib=128))
    assert missing['status'] == 'inconclusive' and missing['pss_delta_kib'] is None

    with TemporaryDirectory() as state:
        env = dict(os.environ, XDG_STATE_HOME=state)

        def cli(*args, cwd=root):
            return json.loads(subprocess.check_output([SDK / 'rattle', *args], cwd=cwd, env=env, timeout=30))
        form = SDK / 'examples/forma'
        trace = cli('context', '--ui', 'Confirm transfer', '--intent', 'debug', '--max-bytes', '8192', '--remember', cwd=form)
        calls = {row['path']: row for row in trace['context'] if row.get('via') in ('calls', 'call_path')}
        post = calls['app::ledger::Ledger::post']
        assert post['from'] == calls['app::App::commit']['id'] and post['evidence'] == 'compiler'
        assert calls['app::transfer::transfer']['from'] == post['id']
        assert not cli('recall')['results']
        saved, = cli('recall', 'transfer', cwd=form)['results']
        assert not saved['stale'] and saved['snapshot'] == trace['snapshot']
        cli('context', '--ui', tap['tap'], '--remember')
        main = root / 'main.rt'
        original = main.read_bytes()
        main.write_bytes(original + b'\n')
        try:
            assert cli('recall', 'update')['results'][0]['stale']
        finally:
            main.write_bytes(original)
        assert all('Log 5 minutes' not in p.read_text() for p in Path(state).rglob('anchors.json'))
    print('Passed: call paths, isolated historical anchors, stale data and comparison budgets')


def live(root, serial):
    def tree():
        return {p.relative_to(root): p.read_bytes() for p in root.rglob('*') if p.is_file()}

    original = tree()
    response = subprocess.check_output([SDK / 'rattle', 'device', 'replay', '--serial', serial, '--params', '-'],
                                       input=json.dumps(dict(steps=steps, infer=True)).encode(), timeout=240)
    report = json.loads(response)
    assert report['status'] == 'candidate_passed' and not report['applied'], report
    assert report['baseline']['status'] == 'mismatch' and report['baseline']['step'] == 2
    assert report['candidate']['observations'] == len(steps) and report['candidate']['tests'] == 'passed'
    assert report['baseline']['tests'] == 'failed' and report['contracts']['written'] == 'unchanged'
    assert report['baseline']['faults']['apk_sha256'] != report['candidate']['faults']['apk_sha256']
    assert tree() == original
    assert replay.query(SERVER, 'edit', **report['proposal'])['candidate'] == report['candidate_id']
    print('Passed: clean Android installs, observed regression, checked correction and replay; project unchanged')

    def device(action, **params):
        return json.loads(subprocess.check_output([SDK / 'rattle', 'device', action, '--serial', serial, '--params', '-'],
                                                  input=json.dumps(params).encode(), timeout=240))

    graph = device('explore', depth=1, max_actions=2)
    edges = {edge['tap']: edge for edge in graph['edges']}
    assert edges['Start over']['status'] == 'no_observable_change'
    transition = edges[tap['tap']]
    assert transition['target'] != transition['source'] and transition['status'] == 'transition'
    # The recorded screen matches, but the unmodified suite still catches the bug.
    characterized = device('replay', **transition['scenario'])
    assert characterized['baseline']['status'] == 'passed' and characterized['status'] == 'tests_not_passed'
    baseline = device('replay', steps=steps, audit={})
    proposed = report['proposal']
    wrong = dict(snapshot=proposed['snapshot'], changes=[proposed['changes'][0] | dict(text='6')])
    invalid = dict(snapshot=proposed['snapshot'], changes=[proposed['changes'][0] | dict(expected='42')])
    candidates = [dict(name='wrong', edit=wrong), dict(name='invalid', edit=invalid), dict(name='correct', edit=proposed)]
    compared = device('replay', steps=steps, audit={}, reproduction=baseline['reproduction'], alternatives=candidates)
    assert compared['eligible'] == ['correct'] and compared['alternatives'][0]['candidate']['status'] == 'mismatch'
    assert compared['alternatives'][1]['status'] == 'blocked'
    assert compared['alternatives'][2]['candidate']['comparison']['status'] == 'observed'
    assert tree() == original
    print('Passed: guarded graph replay and independent alternatives on the same baseline')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--serial')
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        root = Path(folder).resolve() / 'reader'
        subprocess.run([SDK / 'rattle', 'new', root], check=True)
        with (root / 'rattle.toml').open('a') as manifest:
            manifest.write('accessibility = true\n')
        main = root / 'main.rt'
        main.write_bytes(main.read_bytes().replace(b'minutes += 5', b'minutes += 4'))
        os.chdir(root)
        try:
            offline(root)
            discovery(root)
            if args.serial:
                live(root, args.serial)
        finally:
            os.chdir(SDK)
