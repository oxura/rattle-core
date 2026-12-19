"""python3 tests/edit.py ./dev.py (includes real proof stages; run setup-proof.sh first)."""

import json
import os
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path

from agents import Client, cli
from project import library
from verification import TACTIC

LIB = '''// λ: user-owned text
pub struct Record { pub flag: u8 }
impl Record { pub fn read(&self) -> u8 { self.flag } }
pub type Length = u8;
pub const LIMIT: u8 = 3;
pub fn route(x: u8) -> u8 { x }
pub fn other(x: u8) -> u8 { x }
pub fn take(x: u8, y: u8) -> u8 ensures { result ≡ x } { x }
'''
APP = '''use data::route;
pub fn read() -> u8 { /* Δ */ route(1) + route(2) }
'''
PACKET = '''#![total]
#[derive(Clone, Copy)]
pub struct Frame { pub destination: u8, pub ttl: u8, pub payload: u8 }

pub fn forward(frame: Frame, next: u8) -> Frame
    requires { 0 < frame.ttl }
    ensures { result.ttl + 1 ≡ frame.ttl }
    ensures { result.destination ≡ next }
    ensures { result.payload ≡ frame.payload }
{
    Frame { destination: next, ttl: frame.ttl, payload: frame.payload }
}

fn main() -> u8
    ensures { result ≡ 4 }
{
    let packet = Frame { destination: 2, ttl: 5, payload: 42 };
    forward(packet, 6).ttl
}
'''


@contextmanager
def session(command, **env):
    with subprocess.Popen([*command, 'mcp'], env=dict(os.environ, **env),
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        try:
            client = Client(process)
            client.begin()
            yield client.call
        finally:
            process.stdin.close()
            process.wait(timeout=5)
        assert process.returncode == 0


def change(call, target, part, text, source=None):
    info = call('inspect', target=target, sites=True)
    site, = [s for s in info['sites']['results'] if s['part'] == part and (source is None or s['text'] == source)]
    edit = dict(target=info['entity']['id'], part=part, expected=site['text'], text=text)
    if part == 'expression':
        edit['expression'] = site['expression']
    return edit


def digest(obj):
    return sha256(json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def validate(result, root):
    assert not result['applied'] and result['status'] == 'ready', result
    assert digest({k: v for k, v in result.items() if k != 'plan_id'}) == result['plan_id']
    assert digest(result['plan']) == result['provenance']['proposal_sha256']
    outputs = {}
    for entry in result['provenance']['files']:
        path = root / entry['file']
        if entry['before_sha256'] is None:
            assert not path.is_file()
            continue
        data = path.read_bytes()
        assert sha256(data).hexdigest() == entry['before_sha256']
        if 'after_sha256' not in entry:
            continue
        for edit in result['plan']['edits']:
            if edit['file'] == entry['file']:
                start, end = edit['start'], edit['end']
                assert data[start:end] == edit['expected'].encode()
                data = data[:start] + edit['text'].encode() + data[end:]
        assert sha256(data).hexdigest() == entry['after_sha256']
        outputs[entry['file']] = data.decode()
    assert outputs.keys() == {e['file'] for e in result['plan']['edits']}
    return outputs


def exercise(command, root):
    lib = library(root, 'data', '', LIB) / 'lib.rt'
    caller = library(root, 'app', '"//data",', APP) / 'lib.rt'
    spec = root / 'data/specs/Lib.antt'
    spec.parent.mkdir()
    spec.write_text('-- specification\n')
    command = [*command, '--workspace', str(root), '--target', '//app']
    with session(command, RATTLE_PROOF_DIR=str(root / 'missing')) as call, session(command) as second:
        original = call('diagnostics')
        assert not original['total'], original
        snap = original['snapshot']
        def edit(*items, **kw):
            return call('edit', snapshot=snap, changes=items, **kw)
        def blocked(*items, **kw):
            result = edit(*items, **kw)
            assert result['status'] == 'blocked' and result['plan'] is None and result['reasons'], result
            return result
        route = change(call, 'route', 'body', '{ let value = x; value }')
        read = change(call, 'app::read', 'expression', 'route(12)', 'route(1)')
        read2 = change(call, 'app::read', 'expression', 'route(7)', 'route(2)')
        method = change(call, 'data::Record::read', 'body', '{ let b = self.flag; b }')
        sites = call('inspect', target=read['target'], sites=True, limit=1)['sites']
        page = call('inspect', target=read['target'], sites=True, offset=sites['next_offset'])['sites']
        listing = sites['results'] + page['results']
        assert listing == call('inspect', target=read['target'], sites=True)['sites']['results']
        assert any(s.get('type') == 'u8' and s.get('expression') == read['expression'] for s in listing)
        batch = [read, read2, method, route]
        result = edit(*batch)
        output = validate(result, root)
        assert output['app/src/lib.rt'] == APP.replace('route(1)', 'route(12)').replace('route(2)', 'route(7)')
        assert output['data/src/lib.rt'] == LIB.replace('{ self.flag }', method['text']).replace('{ x }', route['text'], 1)
        assert result['proof'] is None and not result['preview']['interfaces']['changed']
        assert any(e['confirmed_total'] == 2 for e in result['impact'])
        assert cli(command, 'edit', snapshot=snap, changes=batch, plan_id=result['plan_id']) == result
        assert second('edit', snapshot=snap, changes=batch[::-1], plan_id=result['plan_id']) == result
        assert digest(dict(result['plan'], edits=[])) != result['provenance']['proposal_sha256']
        edit(*batch, constraints={'preserve_api': False}, plan_id=result['plan_id'], error='stale plan_id')
        edit(route, plan_id=result['plan_id'], error='stale plan_id')
        missing = blocked(route, constraints={'require': 'verify'})
        assert missing['proof']['status'] == 'unavailable'
        call('edit', changes=[read], error='snapshot')
        edit(read, read, error='overlapping')
        edit(dict(route, expected='{ y }'), error='expected text')
        edit(dict(route, target='route'), error='entity id')
        edit(dict(route, start=0), error='unknown')
        edit(dict(read, expression=read2['expression']), error='expected text')
        edit(dict(read, target=route['target']), error='expression token')
        # The ungrouped sum reassociates with the preceding call, although
        # both forms typecheck. Only one preserves the requested AST slot.
        assert 'node_or_contract_owner_changed' in blocked(dict(read2, text='route(6) + 3'))['reasons']
        validate(edit(dict(read2, text='(route(6) + 3)')), root)
        edit(route, constraints={'preserve_api': 'no'}, error='boolean')
        edit(route, constraints={'preserve_contracts': False}, error='unknown')
        edit(route, proofs=[], error='unknown')
        assert blocked(dict(route, text='{ false }'))['preview']['diagnostics']['added']
        for escape in (dict(route, text='{ x } fn extra() {}'), dict(read, text='route(1); route(5)')):
            bad = blocked(escape)
            assert bad['preview']['status'] == 'checked' and 'node_or_contract_owner_changed' in bad['reasons'], bad
        new_dep = dict(route, text='{ other(x) }')
        assert 'dependency_added' in blocked(new_dep, constraints={'no_new_dependencies': True})['reasons']
        validate(edit(new_dep), root)
        for target, text in [('Record', 'pub struct Record { pub flag: u8, pub code: u8 }'),
                             ('Length', 'pub type Length = u16;'), ('flag', 'flag: u8')]:
            item = change(call, target, 'declaration', text)
            assert 'api_changed_or_unavailable' in blocked(item)['reasons']
            validate(edit(item, constraints={'preserve_api': False}), root)
        constant = change(call, 'LIMIT', 'declaration', 'pub const LIMIT: u8 = 5;')
        validate(edit(constant, constraints={'preserve_api': False}), root)
        contract = change(call, 'take', 'declaration', 'pub fn take(x: u8, y: u8) -> u8 { x }')
        assert 'contracts_changed_or_unavailable' in blocked(contract, constraints={'preserve_api': False})['reasons']
        reordered = dict(contract, text=contract['expected'].replace('x: u8, y: u8', 'y: u8, x: u8'))
        assert 'contracts_changed_or_unavailable' in blocked(reordered, constraints={'preserve_api': False})['reasons']
        masked = LIB.replace('pub fn take', '#[test]\npub fn take')
        preview = call('preview', snapshot=snap, edits=[dict(file='data/src/lib.rt', text=masked)])
        assert preview['alternatives'][0]['contracts']['written'] == 'changed', preview
        assert call('diagnostics') == original and (lib.read_text(), caller.read_text()) == (LIB, APP)
        spec.write_text('-- updated\n')
        edit(*batch, plan_id=result['plan_id'], error='stale snapshot')
        spec.write_text('-- specification\n')
        assert edit(*batch, plan_id=result['plan_id']) == result
        caller.write_text(APP + '// unsent work on disk\n')
        second('edit', snapshot=snap, changes=batch, plan_id=result['plan_id'], error='stale snapshot')
        edit(route, error='stale snapshot')
        assert caller.read_text() == APP + '// unsent work on disk\n'
        caller.write_text(APP)
        real = lib.with_name('actual.rt')
        lib.rename(real)
        lib.symlink_to(real.name)
        edit(route, error='aliased input')
        assert real.read_text() == LIB


def repair(command, root):
    src = library(root, 'data', '', LIB) / 'lib.rt'
    api = 'pub fn value(x: u8) -> u8 ensures { result ≡ x } '
    with session([*command, '--workspace', str(root), '--target', '//data']) as call:
        for broken in ('{ false }', '{ x + }', '{ let v = ; x }'):
            src.write_text(api + broken)
            diagnosis = call('diagnostics')
            assert diagnosis['total'] and diagnosis['status'] != 'checked', diagnosis
            snapshot = diagnosis['snapshot']
            sites = call('inspect', target='value', snapshot=snapshot, sites=True)
            assert [s['part'] for s in sites['sites']['results']] == ['body'], sites
            assert sites['sites']['results'][0]['evidence'] == 'written_repair'
            fix = change(call, 'value', 'body', '{ x }', source=broken)
            result = call('edit', snapshot=snapshot, changes=[fix])
            assert validate(result, root)['data/src/lib.rt'] == api + '{ x }'
            assert result['preview']['diagnostics']['removed'] == diagnosis['total']
            assert result['preview']['contracts']['written'] == 'unchanged'
            call('edit', snapshot=snapshot, changes=[dict(fix, part='declaration')], error='no compiler-confirmed')
            assert call('diagnostics') == diagnosis and src.read_text() == api + broken
        # No editing through guessed delimiters or a partial proof-language subtree.
        for text in (api + '{ x + ', api + '{ let c = || ensures { result ≡ x } { x }; x + }'):
            src.write_text(text)
            bad = call('diagnostics')
            assert bad['total'], bad
            search = call('search', query='value', kind='function')
            for item in search['results']:
                assert not call('inspect', target=item['id'], sites=True)['sites']['total']
            preview = call('preview', snapshot=bad['snapshot'], edits=[dict(file='data/src/lib.rt', text=api+'{ x }')])
            assert preview['alternatives'][0]['contracts']['written'] != 'unchanged', preview
        src.write_text(api + '{ false }\npub fn another() -> bool { 1 }')
        before = call('diagnostics')
        fix = change(call, 'value', 'body', '{ x }')
        incomplete = call('edit', snapshot=before['snapshot'], changes=[fix])
        assert incomplete['status'] == 'blocked' and not incomplete['plan']
        other = change(call, 'another', 'body', '{ true }')
        validate(call('edit', snapshot=before['snapshot'], changes=[fix, other]), root)


def forward(command, root):
    (root / 'src').mkdir()
    (root / 'proofs').mkdir()
    src = root / 'src/main.rt'
    src.write_text(PACKET)
    (root / 'proofs/Lib.antt').write_text(TACTIC)
    (root / 'BUILD.bazel').write_text('rattle_binary(name="router")\n')
    with session([*command, '--workspace', str(root)]) as call:
        search = call('search', query='forward')
        item, = search['results']
        target = item['id']
        snap = search['snapshot']
        assert 'result.payload' in str(call('context', target=target, snapshot=snap, intent='implement'))
        assert call('impact', target=target, snapshot=snap)['confirmed_total'] == 1
        failure = call('proof', target=target, snapshot=snap)['alternatives'][0]
        assert failure['status'] == 'not_verified' and failure['stages'][-1]['goals'], failure
        good = change(call, target, 'body', '{ Frame { destination: next, ttl: frame.ttl - 1, payload: frame.payload } }')
        bad = dict(good, text=good['text'].replace('payload: frame.payload', 'payload: next'))
        def check(change, stage, **kw):
            return call('edit', snapshot=snap, changes=[change], constraints={'require': stage}, **kw)
        rejected = check(bad, 'verify')
        assert rejected['status'] == 'blocked' and not rejected['plan'] and rejected['preview']['status'] == 'checked', rejected
        assert rejected['proof']['status'] == 'not_verified' and rejected['proof']['stages'][-1]['goals']
        trial = check(good, 'trial')
        assert trial['proof']['status'] == 'trial_passed' and not trial['proof']['mir_verdicts'], trial
        result = check(good, 'verify')
        assert validate(result, root)['src/main.rt'] == PACKET.replace(good['expected'], good['text'])
        assert result['proof']['status'] == 'mir_verdict' and result['proof']['mir_verdicts'] == 1
        assert trial['plan_id'] != result['plan_id'] and trial['candidate'] == result['candidate']
        assert trial['proof']['inputs_sha256'] == result['proof']['inputs_sha256']
        assert all(s['artifact'] and not s['axioms'] for s in result['proof']['stages'])
        assert check(good, 'verify', plan_id=result['plan_id']) == result
        assert src.read_text() == PACKET and call('diagnostics')['snapshot'] == snap


if __name__ == '__main__':
    for run in (exercise, repair, forward):
        with tempfile.TemporaryDirectory(prefix='edit λ ') as folder:
            run(sys.argv[1:], Path(folder))
