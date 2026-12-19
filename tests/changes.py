"""Run with python3 tests/changes.py ./dev.py."""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

from agents import Client, cli
from project import library

MATH = '''pub fn left(x: u8) -> u8
    ensures { result ≡ x }
{ x }
pub fn right(x: u8) -> u8 { x }
pub use left as selected;
'''
APP = '''use math::selected as fetch;
pub fn read() -> u8 { /* λ */ fetch(2) }
pub fn twice() -> u8 { read() + read() }
pub fn top() -> u8 { twice() }
fn local(x: u8) -> u8 { let y = x; y }
fn inferred() { let number = 2u8; }
fn recursive() -> u8 { recursive() }
'''


def patch(file, text):
    return {'file': file, 'text': text}


def exercise(command, root, api, app, spec, client):
    call = client.call
    impact = call('impact', target='math::left')
    assert impact == cli(command, 'impact', target='math::left')
    assert impact['confirmed_total'] == 1 and impact['confirmed'][0]['source']['name'] == 'read', impact
    assert [m['entity']['name'] for m in impact['potential']['results']] == ['twice', 'top'], impact
    assert [len(m['path']) for m in impact['potential']['results']] == [3, 4], impact
    assert impact['related_units'][0]['name'] == 'app'
    assert call('impact', target='math::left', depth=1)['depth_limited']
    assert call('impact', target='read', limit=1)['confirmed_truncated']
    cycle = call('impact', target='recursive', depth=16)
    assert cycle['confirmed_total'] == 1 and not cycle['potential']['total'], cycle
    call('impact', target='recursive', depth=0, error='depth')
    snap = impact['snapshot']
    math, user = (str(p.relative_to(root)) for p in (api, app))
    variants = [
        ('mistake', [patch(math, MATH.replace('left(x: u8)', 'left(x: u8, z: u8)'))]),
        ('rebind', [patch(math, MATH.replace('use left', 'use right'))]),
        ('body', [patch(math, MATH.replace('{ x }', '{ 0 }', 1))]),
        ('swap-contract', [patch(math, MATH.replace('result ≡ x', 'result ≡ 0'))]),
        ('shadow', [patch(user, APP.replace('x; y }', 'x; let y = 3u8; y }'))]),
        ('type', [patch(user, APP.replace('2u8;', '2u32;'))]),
        ('coordinated', [patch(math, MATH.replace('left(x: u8)', 'left(x: u8, z: u8)')),
                         patch(user, APP.replace('fetch(2)', 'fetch(2, 3)'))]),
    ]
    alternatives = [{'name': n, 'edits': e} for n, e in variants]
    response = call('preview', snapshot=snap, alternatives=alternatives)
    assert response['applied'] is False and response['proofs'] == 'not_checked'
    assert response['spec_files'] == 1
    results = {r['name']: r for r in response['alternatives']}
    bad = results['mistake']
    assert bad['diagnostics']['added'] and bad['interfaces']['changed'] >= 1, bad
    assert any(e.get('after', {}).get('file') == user for e in bad['events'] if e['kind'] == 'diagnostic_added'), bad
    rebinding = results['rebind']
    assert rebinding['status'] == 'checked' and rebinding['interfaces']['changed'] == 1, rebinding
    assert any(e['kind'] == 'resolution_changed' and e['name'] == 'fetch' and e['before'] == 'math::left'
               and e['after'] == 'math::right' for e in rebinding['events']), rebinding
    assert rebinding['dependencies'] == {'added': 1, 'removed': 1}
    body = results['body']
    assert body['status'] == 'checked' and body['interfaces']['changed'] == 0, body
    assert body['contracts']['written'] == 'unchanged' and body['diagnostics']['after'] == 0
    assert results['swap-contract']['status'] == 'protected', results
    assert any(e['kind'] == 'binding_changed' for e in results['shadow']['events']), results['shadow']
    # A broad replacement obscures the correspondence for an unchanged
    # use of y. It is not evidence of an unchanged binding.
    broad = patch(user, APP.replace('x; y }', 'x; let y = 3u8; y }') + '// next revision\n')
    uncertain = call('preview', snapshot=snap, edits=[broad])['alternatives'][0]
    assert uncertain['unmatched_sites'] > 0
    assert not results['coordinated']['diagnostics']['after'] and results['coordinated']['status'] == 'protected', results['coordinated']
    assert any(e['kind'] == 'binding_type_display_changed' and e['before'] == 'u8' and e['after'] == 'u32'
               for e in results['type']['events']), results['type']
    assert len({r['candidate'] for r in results.values()}) == len(variants)
    # Warm branches must agree with a fresh process even as the overlay
    # switches units, disappears, and comes back after a failed module load.
    for proposal in ([patch(user, 'mod absent;\\n' + APP)], [patch(math, MATH)],
                     variants[1][1], variants[6][1], variants[0][1], variants[2][1]):
        request = dict(snapshot=snap, edits=proposal)
        assert call('preview', **request) == cli(command, 'preview', **request)
    page = call('preview', snapshot=snap, alternatives=[alternatives[1]], limit=1)['alternatives'][0]
    assert page['events'] == rebinding['events'][:1] and page['next_offset'] == 1
    assert page['resolution_changes'] == rebinding['resolution_changes']
    page = call('preview', snapshot=snap, alternatives=[alternatives[1]], offset=1)['alternatives'][0]
    assert page['events'] == rebinding['events'][1:] and page['next_offset'] is None
    assert call('preview', snapshot=snap, alternatives=alternatives[::-1])['alternatives'] == response['alternatives'][::-1]
    assert call('diagnostics')['snapshot'] == snap and (api.read_text(), app.read_text()) == (MATH, APP)
    assert call('impact', target='math::left') == impact
    start = APP.encode().index(b'fetch(2)') + 6
    replace = dict(file=user, start=start, end=start + 1, expected='2', text='false')
    single = call('preview', snapshot=snap, edits=[replace])
    assert single['alternatives'][0]['diagnostics']['added'] > 0
    stdin = subprocess.check_output([*command, 'preview', '--params', '-'], input=json.dumps(
        {'snapshot': snap, 'edits': [replace]}).encode(), timeout=10)
    assert json.loads(stdin) == single
    call('preview', edits=[replace], error='requires a snapshot')
    call('preview', snapshot=snap, alternatives=alternatives[:1] * 2, error='distinct')
    call('preview', snapshot=snap, alternatives=alternatives, edits=[replace], error='not both')
    call('preview', snapshot=snap, edits=[dict(replace, other=1)], error='unknown')
    call('preview', snapshot=snap, edits=[replace, replace], error='overlapping')
    call('preview', snapshot=snap, edits=[dict(replace, expected='4')], error='expected text')
    call('preview', snapshot=snap, edits=[dict(replace, start=APP.encode().index('λ'.encode()) + 1)], error='UTF-8')
    call('preview', snapshot=snap, edits=[patch('../lib.rt', '')], error='loaded source')
    call('preview', snapshot=snap, edits=[patch('math/specs/Lib.antt', '')], error='protected')
    extra = app.with_name('addition.rt')
    extra.write_text('pub fn extra() {}')
    add_module = [patch(user, APP + 'mod addition;\n')]
    fresh = call('preview', snapshot=snap, edits=add_module)['alternatives'][0]
    assert any(e['kind'] == 'module_added' and e['file'].endswith('addition.rt') for e in fresh['events'])
    extra.write_text('pub fn extra() -> bool { 1 }')
    broken = call('preview', snapshot=snap, edits=add_module)['alternatives'][0]
    assert broken['candidate'] != fresh['candidate'] and broken['diagnostics']['added'] == 1, broken
    extra.unlink()
    for name in ('a', 'b'):
        app.with_name(name + '.txt').write_text(name)
    with_input = APP + """pub fn text() -> &'static str { include_str!("a.txt") }\n"""
    app.write_text(with_input)
    includes = call('diagnostics')['snapshot']
    switched = call('preview', snapshot=includes, edits=[patch(user, with_input.replace('a.txt', 'b.txt'))])['alternatives'][0]
    uses = {(e['kind'], e['target']) for e in switched['events'] if e.get('relation') == 'includes'}
    assert uses == {('dependency_added', 'app/src/b.txt'), ('dependency_removed', 'app/src/a.txt')}, switched
    app.with_name('a.txt').write_text('another version')
    call('preview', snapshot=includes, edits=[replace], error='stale snapshot')
    app.write_text(APP)
    spec.write_text('-- different specification\n')
    call('preview', snapshot=snap, edits=[replace], error='stale snapshot')
    spec.write_text('-- specification\n')
    assert call('diagnostics')['snapshot'] == snap
    with subprocess.Popen([*command, 'mcp'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as other:
        try:
            parallel = Client(other)
            parallel.begin()
            assert parallel.call('diagnostics')['snapshot'] == snap
            assert parallel.call('preview', snapshot=snap, edits=[replace]) == single
            api.write_text('// another agent\n' + MATH)
            call('preview', snapshot=snap, edits=[replace], error='stale snapshot')
            parallel.call('impact', target=impact['target']['id'], error='stale entity')
            api.write_text(MATH)
        finally:
            other.stdin.close()
            other.wait(timeout=5)
    app.write_text(APP.replace('fetch(2)', 'fetch(false)'))
    call('preview', snapshot=snap, edits=[replace], error='stale snapshot')
    current = call('diagnostics')
    assert current['total'] > 0
    def candidate(text):
        return call('preview', snapshot=current['snapshot'], edits=[patch(user, text)])['alternatives'][0]
    shifted = candidate('// shifted\n' + app.read_text())
    assert shifted['diagnostics']['added'] == shifted['diagnostics']['removed'] == 0, shifted
    hidden = candidate('mod missing;\n' + app.read_text())
    assert hidden['diagnostics']['not_observed'] and not hidden['diagnostics']['removed'], hidden
    fixed = candidate(APP)
    assert fixed['diagnostics']['removed'] == current['total'] and fixed['status'] == 'checked', fixed
    assert call('diagnostics') == current
    app.write_text(APP + 'mod spec;\n')
    app.with_name('spec.rt').write_text('pub fn keep(x: u8) -> u8 ensures { result ≡ x } { x }')
    snap = call('diagnostics')['snapshot']
    removed = call('preview', snapshot=snap, edits=[patch(user, APP)])['alternatives'][0]
    assert removed['status'] == 'protected' and any(e['kind'] == 'module_removed' for e in removed['events']), removed
    call('preview', snapshot=snap, edits=[patch(user, APP), patch('app/src/spec.rt', '')], error='detached')
    incomplete = call('preview', snapshot=snap, edits=[patch(math, 'mod missing;\n' + MATH.replace('result ≡ x', 'result ≡ 0'))])['alternatives'][0]
    assert incomplete['status'] == 'protected' and incomplete['diagnostics']['added'] and incomplete['interfaces']['unavailable'], incomplete


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='changes λ ') as folder:
        root = Path(folder)
        api = library(root, 'math', '', MATH) / 'lib.rt'
        app = library(root, 'app', '"//math",', APP) / 'lib.rt'
        spec = root / 'math/specs/Lib.antt'
        spec.parent.mkdir()
        spec.write_text('-- specification\n')
        command = [*sys.argv[1:], '--workspace', folder, '--target', '//app']
        with subprocess.Popen([*command, 'mcp'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
            try:
                client = Client(process)
                client.begin()
                exercise(command, root, api, app, spec, client)
            finally:
                process.stdin.close()
                process.wait(timeout=5)
            assert process.returncode == 0
