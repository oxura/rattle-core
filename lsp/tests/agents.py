"""Run with python3 tests/agents.py ./dev.py."""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from project import library

LIB = '''#[derive(Clone, Copy)]
pub struct Counter { hidden: u8, pub value: u8 }
pub fn next(x: u8) -> u8
    ensures { result ≡ x }
{ x }
'''
APP = '''use math::{Counter, next as step};
mod other { pub fn next(x: u8) -> u8 { x } }
pub fn update(c: &mut Counter) {
    c.value = step(c.value); // next(0) is a comment
}
pub fn borrow(c: &Counter) -> &u8 { &c.value }
pub fn independent() -> u8 { other::next(0) }
'''


def cli(command, op, **args):
    proc = subprocess.run([*command, op, '--params', json.dumps(args)], capture_output=True, timeout=15)
    assert proc.returncode == 0, (proc.stdout, proc.stderr)
    return json.loads(proc.stdout)


class Client:
    def __init__(self, server):
        self.server = server
        self.serial = 0

    def send(self, method, params, notify=False):
        self.serial += 1
        packet = {'jsonrpc': '2.0', 'method': method, 'params': params}
        if not notify:
            packet['id'] = self.serial
        self.server.stdin.write(json.dumps(packet).encode() + b'\n')
        self.server.stdin.flush()
        if not notify:
            message = json.loads(self.server.stdout.readline())
            assert message['id'] == self.serial, message
            return message

    def begin(self):
        assert self.send('tools/list', {})['error']['code'] == -32002
        init = self.send('initialize', {'protocolVersion': '2025-11-25', 'capabilities': {},
                                       'clientInfo': {'name': 'integration', 'version': '1'}})
        assert init['result']['protocolVersion'] == '2025-11-25', init
        self.send('notifications/initialized', {}, notify=True)
        tools = self.send('tools/list', {})['result']['tools']
        assert {tool['name'] for tool in tools} == {f'rattle_{op}' for op in (
            'inspect', 'search', 'context', 'diagnostics', 'impact', 'preview', 'verify', 'proof', 'edit')}

    def call(self, op, error=None, **args):
        result = self.send('tools/call', {'name': f'rattle_{op}', 'arguments': args})['result']
        text = result['content'][0]['text']
        if error is not None:
            assert result['isError'] and error in text, text
            return
        assert not result.get('isError'), text
        if op == 'context':
            assert len(text.encode()) <= args.get('max_bytes', 8192)
        assert json.loads(text) == result['structuredContent']
        return result['structuredContent']


def graph_coverage(call, caller):
    source = APP + '''static PAYLOAD: [u8; 2] = [1, 2];
fn bytes() -> &'static [u8; 2] { b"ok" }
fn promoted() -> &'static u8 { &7u8 }
fn stored() -> &'static [u8; 2] { &PAYLOAD }
fn optional(x: u8) -> Option<u8> { Some(x) }
enum Tag { Count { value: u8 }, Other { value: u8 } }
fn count(value: u8) -> Tag { Tag::Count { value } }
fn unpack(t: Tag) -> u8 {
    match t { Tag::Count { value: x } => x, Tag::Other { value: y } => y }
}
#[derive(Drop)]
struct Pair { first: u8, second: u8 }
fn reset(p: Pair) -> Pair { Pair { first: 0, ..p } }
'''
    caller.write_text(source)
    checked = call('diagnostics')
    assert checked['status'] == 'checked', checked

    def preview(text):
        return call('preview', snapshot=checked['snapshot'],
                    edits=[{'file': 'app/src/lib.rt', 'text': text}])['alternatives'][0]

    # The compiler's storage for literals isn't a missing declaration. Real
    # statics still have an address, and SDK items still have comparable paths.
    for name in ('bytes', 'promoted'):
        data = call('inspect', target=name)
        assert data['body'] == 'compiler' and data['outgoing'] == 0, data
    storage = call('search', related='PAYLOAD', relation='borrows')
    assert [e['name'] for e in storage['results']] == ['stored'], storage
    sdk = call('search', related='optional', direction='outgoing')['relations']
    assert sdk['without_source'] > 0 and sdk['without_path'] == 0, sdk
    neutral = preview(source.replace('b"ok"', 'b"no"').replace('&7u8', '&8u8'))
    assert neutral['status'] == 'checked' and neutral['partial_comparisons'] == 0, neutral
    assert neutral['dependencies'] == {'added': 0, 'removed': 0}, neutral
    real = preview(source.replace('b"ok"', '&PAYLOAD'))
    assert any(e['kind'] == 'dependency_added' and e['target'] == 'app::PAYLOAD'
               and e['relation'] == 'borrows' for e in real['events']), real

    field = call('inspect', target='app::Tag::Count::value')
    assert field['entity']['evidence'] == 'compiler', field
    assert field['parent'] == call('inspect', target='app::Tag::Count')['entity']['id']
    target = field['entity']['id']
    declaration, = call('inspect', target=target, sites=True)['sites']['results']
    assert declaration['text'] == 'value: u8' and declaration['type'] == 'u8', declaration
    edit = call('edit', snapshot=checked['snapshot'], changes=[dict(
        target=target, part='declaration', expected=declaration['text'], text='value: bool')])
    assert not edit['plan'] and edit['preview']['diagnostics']['added'], edit
    assert {(e['relation'], e['path']) for e in field['results'] if e.get('direction') == 'incoming'} == {
        ('writes', 'app::count'), ('reads', 'app::unpack')}, field
    moved = preview(source.replace('Tag::Count { value }', 'Tag::Other { value }'))
    assert any(e['kind'] == 'dependency_added' and e['target'] == 'app::Tag::Other::value'
               and e['relation'] == 'writes' for e in moved['events']), moved
    rest = call('impact', target='app::Pair::second')
    assert {(e['source']['name'], e['relation'], e['origin']) for e in rest['confirmed']} == {
        ('reset', 'reads', 'implicit'), ('reset', 'writes', 'implicit')}, rest

    caller.write_text(source + '''trait Metric { fn metric(&self) -> u8; }
impl Metric for Pair { fn metric(&self) -> u8 { self.first } }
fn concrete(v: &Pair) -> u8 { v.metric() }
fn generic<T: Metric>(v: &T) -> u8 { v.metric() }
fn dynamic(v: &dyn Metric) -> u8 { v.metric() }
fn provider(v: Pair) -> impl Metric { v }
fn delegate(v: Pair) -> impl Metric { provider(v) }
''')
    checked = call('diagnostics')
    assert checked['status'] == 'checked', checked
    opaque = call('inspect', target='app::provider')
    assert opaque['compiler_path'] == 'app::provider' and opaque['body'] == 'compiler', opaque
    assert [s['name'] for s in call('search', related=opaque['entity']['id'], relation='calls')['results']] == ['delegate']
    bound = call('search', related='app::Metric', relation='uses_type')
    assert {'generic', 'dynamic', 'provider', 'delegate'} <= {e['name'] for e in bound['results']}, bound
    dispatch = call('search', related='app::Metric::metric', relation='dispatches')
    assert [e['name'] for e in dispatch['results']] == ['dynamic'], dispatch
    implementation = call('search', related='app::Pair::metric', relation='calls')
    assert [e['name'] for e in implementation['results']] == ['concrete'], implementation
    dyn = call('inspect', target='dynamic')
    assert dyn['relations']['indirect'] > 0, dyn
    assert call('search', related='generic', direction='outgoing')['relations']['deferred'] > 0
    change = {'target': dyn['entity']['id'], 'part': 'body', 'expected': '{ v.metric() }',
              'text': '{ v.metric() + 0 }'}
    edit = call('edit', snapshot=checked['snapshot'], changes=[change], constraints={'no_new_dependencies': True})
    assert edit['status'] == 'blocked' and 'incomplete_dependency_comparison' in edit['reasons'], edit
    assert edit['preview']['indirect_sites'] > 0, edit


def exercise(command, api, caller):
    initial = cli(command, 'search', query='next', kind='function')
    assert initial['status'] == 'checked', cli(command, 'diagnostics')
    assert {e['unit'] for e in initial['results']} == {'app', 'math'}, initial
    key = next(e['id'] for e in initial['results'] if e['unit'] == 'math')
    inspected = cli(command, 'inspect', target=key)
    assert inspected['incoming'] == 1 and 'ensures' in inspected['declaration'], inspected
    with subprocess.Popen([*command, 'mcp'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        try:
            client = Client(process)
            client.begin()
            call = client.call
            assert client.send('tools/call', {'name': 'no_such_tool'})['error']['code'] == -32602
            assert call('inspect', target=key) == inspected
            call('inspect', target='next', error='ambiguous')
            files = call('search', map=True)['results']
            assert files[1]['compiler_uses'] == [{'unit': 'math', 'file': 'math/src/lib.rt'}], files
            assert files[1]['deps'] == ['math'] and files[0]['deps'] == []
            assert call('search', map=True, limit=1, offset=1)['results'] == files[1:]
            call('search', map=True, source='step', error='choose one')
            call('context', task='next', error='ambiguous')
            call('context', at='app/src/lib.rt:0', error='one-based')
            assert call('context', at='app/src/lib.rt:4')['path'] == 'app::update'
            task = call('context', task='value step', max_bytes=1536)
            assert task['path'] == 'app::update' and ['value', 'resolved_use'] in task['context'][0]['matches'], task
            assert call('search', ui='next(0) is a comment')['results'] == []
            call('search', relation='calls', error='require related')
            call('context', target='update', max_bytes=511, error='max_bytes')
            call('diagnostics', file='missing.rt', error='not in')
            call('search', returns=True, error='expected string')
            call('search', file='other.rt', error='file is not in')
            call('search', source='', error='expected string')
            contract, = call('search', query='next math', source='result ≡ x', file='math/src/lib.rt')['results']
            assert contract['id'] == key and contract['match']['evidence'] == 'literal'
            a, b = contract['match']['bytes']
            assert LIB.encode()[a:b].decode() == 'result ≡ x' and contract['range']['start']['line'] == 2
            clue, = call('search', source='next(0) is a comment', kind='function')['results']
            assert clue['name'] == 'update' and 'via' not in clue
            assert call('search', related=key, relation='calls', source='step(c.value)')['results'][0]['via']['relation'] == 'calls'
            call('search', limit=0, error='limit')
            page = call('search', query='next', kind='function', limit=1)
            tail = call('search', query='next', kind='function', offset=page['next_offset'])
            assert page['results'] + tail['results'] == initial['results']
            typed = call('search', returns='u8', accepts='u8')
            assert {s['id'] for s in typed['results']} == {s['id'] for s in initial['results']}, typed
            for role, names in [('calls', {'update'}), ('references', set())]:
                hits = call('search', related=key, relation=role)
                assert {e['name'] for e in hits['results']} == names, hits
            counter = call('inspect', target='math::Counter')
            assert {m['member']['name'] for m in counter['results'] if 'member' in m} == {'hidden', 'value'}, counter
            field, = call('search', query='value', kind='field', unit='math')['results']
            for role, name in [('writes', 'update'), ('reads', 'update'), ('borrows', 'borrow')]:
                hits = call('search', related=field['id'], relation=role)
                assert [e['name'] for e in hits['results']] == [name], hits
            update = call('context', target='update')
            assert 'result ≡ x' in str(update) and 'independent' not in str(update), update
            assert update['proofs'] == 'unavailable'
            short = call('context', target='update', max_bytes=512)
            assert short['truncated'] and short['omitted'] > 0, short
            review = call('context', target=key, intent='review')
            assert 'update' in str(review) and 'independent' not in str(review), review
            before = api.stat().st_mtime_ns
            api.write_text(LIB.replace('{ x }', '{ 0 }'))
            os.utime(api, ns=(before, before))
            call('inspect', target=key, error='stale entity')
            call('diagnostics', snapshot=initial['snapshot'], error='stale snapshot')
            api.write_text(LIB.replace('-> u8', '-> bool').replace('{ x }', '{ true }'))
            errors = call('diagnostics', file='app/src/lib.rt')
            assert errors['status'] == 'partial' and errors['results'][0]['category'] == 'type', errors
            assert 'bool' in str(errors) and 'u8' in str(errors), errors
            debug = call('context', target='update', intent='debug')
            assert 'diagnostic' in str(debug) and debug['evidence'] != 'compiler', debug
            api.unlink()
            blocked = call('diagnostics')
            assert {e['category'] for e in blocked['results']} >= {'load', 'dependency'}, blocked
            assert call('search', query='update')['results'][0]['evidence'] == 'syntax'
            api.write_text(LIB)
            assert call('diagnostics')['total'] == 0
            assert call('inspect', target=key) == inspected
            caller.write_text(APP + 'mod extra;\n')
            assert call('diagnostics')['results'][0]['load_path'].endswith('extra.rt')
            child = caller.with_name('extra.rt')
            child.write_text('/// Rebuild the evidence table\npub fn fresh() -> bool { true }\n')
            entry, = call('search', source='evidence table', file='app/src/extra.rt')['results']
            assert entry['name'] == 'fresh' and entry['match']['range']['start']['line'] == 0
            assert call('search', query='fresh')['total'] == 1
            clue = call('context', task='rebuild evidence')
            assert clue['id'] == entry['id'] and clue['context'][0]['matches'][0] == ['rebuild', 'docs']
            child.write_text('pub fn fresh() -> bool { true }\npub fn bad() { let a = ; }\n')
            assert call('diagnostics')['status'] == 'partial'
            assert call('search', query='fresh')['results'][0]['evidence'] != 'compiler'
            caller.write_text(APP)
            assert call('search', query='fresh')['total'] == 0
            caller.write_text(APP + '''const GREETING: &str = concat!("h", "i");
fn greet() -> &'static str { GREETING }
''')
            expanded = call('inspect', target='GREETING')
            assert expanded['entity']['evidence'] == 'compiler' and expanded['incoming'] == 1, expanded
            graph_coverage(call, caller)
            (api.parents[1] / 'BUILD.bazel').write_text('')
            call('diagnostics', error='configuration changed')
        finally:
            process.stdin.close()
            process.wait(timeout=5)
        assert process.returncode == 0


def test_paths(command, root):
    library(root, 'data', '', 'pub fn rate() -> u8 { 5 }\npub fn other() -> u8 { 8 }\n')
    (root / 'BUILD.bazel').write_text('program_test("shipping", 0, deps=["//data"])\n')
    (root / 'src').mkdir()
    (root / 'src/main.rt').write_text('fn total() -> u8 { data::rate() }\nfn main() -> u8 { total() }\n')
    cmd = [*command, '--workspace', root]
    rate = cli(cmd, 'impact', target='rate', offset=1)
    test, = rate['tests']['candidates']
    assert test['checked'] and test['via'] == 'static_path' and test['path'][0] == rate['target']['id']
    caller = cli(cmd, 'inspect', target=test['path'][-1])['entity']
    assert caller['name'] == 'total' and caller['unit'] == 'shipping'
    fallback, = cli(cmd, 'impact', target='other')['tests']['candidates']
    assert fallback['via'] == 'unit_dependency' and not fallback['path']


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='agent λ ') as directory:
        root = Path(directory)
        api = library(root, 'math', '', LIB) / 'lib.rt'
        app = library(root, 'app', '"//math",', APP) / 'lib.rt'
        exercise([*sys.argv[1:], '--workspace', directory, '--target', '//app'], api, app)
        test_paths(sys.argv[1:], root / 'tests')
