"""Run with python3 tests/intellisense.py ./dev.py --stdio."""

import asyncio
import sys

from stdio import DOC, pos, run, transport

MODEL = '''#[derive(Drop)]
struct Cell<T: Drop> { value: T }
impl<T: Drop> Cell<T> {
    fn get(&self) -> &T { &self.value }
    fn sum(&self, a: u8, b: u8) -> u8 { a + b }
}
#[derive(Drop)]
struct Other { unrelated: u8 }
fn make() -> Cell<u8> { Cell { value: 1 } }
'''


async def exercise(server):
    _, send, receive, request = transport(server)
    capabilities = {'workspace': {'workspaceEdit': {'documentChanges': True}}}
    await request('initialize', {'capabilities': capabilities, 'rootUri': None})
    send('initialized', {})
    version = 0
    point = None

    async def edit(marked, valid=False):
        nonlocal version, point
        prefix, tail = marked.split('|')
        text = prefix + tail
        point = pos(prefix.count('\n'), len(prefix.split('\n')[-1].encode('utf-16-le')) // 2)
        version += 1
        if version == 1:
            send('textDocument/didOpen', {'textDocument': {
                **DOC, 'text': text, 'version': version, 'languageId': 'rattle'}})
        else:
            send('textDocument/didChange', {'textDocument': {**DOC, 'version': version},
                                           'contentChanges': [{'text': text}]})
        event = await receive()
        assert event['method'] == 'textDocument/publishDiagnostics', event
        assert event['params']['version'] == version
        if valid:
            assert not event['params']['diagnostics'], event
        return event['params']['diagnostics']

    async def query(feature, error=None, **extra):
        return await request('textDocument/' + feature, {'textDocument': DOC, 'position': point, **extra}, error=error)

    async def complete():
        return {v['label']: v.get('detail') for v in await query('completion')}

    await edit(MODEL + 'fn demo() -> u8 { let c = make(); c.va|lue }', valid=True)
    assert 'u8' in str(await query('hover'))
    assert (await query('definition'))['range']['start'] == pos(1, 23)
    for expression in ['let c = make(); c.| }', 'make().|', 'let c: Cell<u8> = make(); c.| }',
                       'let c = make(); let x = c.|', 'let c = make(); let y = ; c.| }',
                       'let c = make(); let _ = vec![1u8]; c.| }',
                       'let c = make(); c.|\n let y = 2; }',
                       'let c = make(); if c.| { } }',
                       'let c = Cell { value: 3u8 }; c.| }']:
        errors = await edit(MODEL + 'fn demo() { ' + expression)
        assert errors, expression  # speculative edits must never hide the real syntax error
        items = await complete()
        assert {'value', 'sum', 'get'} <= items.keys() and 'unrelated' not in items, (expression, items)
        assert 'u8' in items['value'], items
    await edit(MODEL + 'fn demo() { make().get().checked_a| }')
    assert 'checked_add' in await complete()
    await edit('trait Has { fn foo(&self) -> u8; }\nfn call<T: Has>(v: &T) -> u8 { v.| }')
    assert 'foo' in await complete()
    await edit('fn demo() { let v: Ve| }')
    assert 'Vec' in await complete()
    await edit('fn demo() { let mut v = Vec::<u8>::new(); v.push(| }')
    help_ = await query('signatureHelp')
    assert help_['signatures'][0]['parameters'] == [{'label': 'u8'}], help_
    await edit('fn demo() { let mut v = Vec::<u8>::new(); v.pus|h(1); }', valid=True)
    assert 'u8' in str(await query('hover'))
    await edit('fn demo() { let v = Vec::<u8>::new(); let part = v.pu| }')
    assert 'push' in await complete()
    await edit('fn demo() { let v = Vec::<u8>::new(); v.pu| }')
    assert 'push' in await complete()
    await edit('use std::mem::{take, replace};\nfn demo() { let v = { vec![1u8] }; v.| }')
    assert 'iter' in await complete()
    await edit('fn demo() { let v = vec![1u8]; v.it| }')
    assert 'iter' in await complete()
    await edit('fn demo() { let s = String::new(); s.ch| }')
    assert 'chars' in await complete()
    await edit('fn demo() { let a = [1u8, 2]; a.it| }')
    assert 'iter' in await complete()
    await edit('fn demo() { let n: u8 = 1; n.checked_add(| }')
    help_ = await query('signatureHelp')
    assert help_['signatures'][0]['parameters'] == [{'label': 'u8'}], help_
    await edit('fn demo() { Vec::ne| }')
    assert 'new' in await complete()
    await edit('fn demo() { std::mem::repl| }')
    assert 'replace' in await complete()
    await edit('mod data { pub struct Item { pub x: u8, hidden: u8 } }\n'
               'use data::Item;\nfn demo(x: &Item) { x.| }')
    fields = await complete()
    assert 'x' in fields and 'hidden' not in fields, fields
    await edit(MODEL + 'fn demo() { let c = make(); c.ge| }')
    assert set(await complete()) == {'get'}
    await edit(MODEL + 'fn demo() { let c = Other { unrelated: 1 }; c.| }')
    items = await complete()
    assert 'unrelated' in items and 'value' not in items, items
    await edit(MODEL + 'fn demo() { let c = make(); c.sum(1, |')
    help_ = await query('signatureHelp')
    assert help_ and help_['activeParameter'] == 1, help_
    assert [p['label'] for p in help_['signatures'][0]['parameters']] == ['a: u8', 'b: u8'], help_
    for fragment in ['// make().|\n', '/* make().| */', 'let a = "make().|";']:
        await edit(MODEL + 'fn demo() { ' + fragment + ' }')
        assert not await complete()
        assert await query('signatureHelp') is None

    imports = '''mod math { pub fn add(a: u8, b: u8) -> u8 { a + b } fn secret() {} }
use math::add as plus;
'''
    await edit(imports + 'fn demo() { math::| }')
    items = await complete()
    assert 'add' in items and 'secret' not in items, items
    await edit(imports.split('use')[0] + 'use math::|\n')
    items = await complete()
    assert 'add' in items and 'secret' not in items, items
    await edit('use std::mem::|')
    assert 'replace' in await complete()
    await edit('use std::|')
    assert 'mem' in await complete()
    await edit('fn demo() { use std::mem::take; ta| }')
    assert 'take' in await complete()
    await edit(imports.split('use')[0] + 'use math::ad|;\nfn demo() {}')
    assert 'add' in await complete()
    await edit('struct Thing { n:u8 }\nfn demo(x: &Th|ing) -> &Thing { x }', valid=True)
    refs = await query('references', context={'includeDeclaration': True})
    assert [site['range']['start'] for site in refs] == [pos(0, 7), pos(1, 12), pos(1, 23)], refs
    await edit(imports + 'fn demo() { pl| }')
    assert 'plus' in await complete()
    await edit(imports + 'fn demo() -> u8 { plus(plus(1, 2), |')
    help_ = await query('signatureHelp')
    assert help_ and help_['activeParameter'] == 1 and 'fn add' in help_['signatures'][0]['label'], help_
    await edit(imports + 'fn demo() -> u8 { let n = pl|us(1, 2); n }', valid=True)
    assert (await query('definition'))['range']['start'] == pos(0, 18)
    refs = await query('references', context={'includeDeclaration': False})
    assert {r['range']['start']['line'] for r in refs} == {1, 2}, refs
    await edit('fn f(x: u8) -> u8 { let va|lue = x; { let value = 3; } value }', valid=True)
    assert (await query('prepareRename'))['placeholder'] == 'value'
    changes = (await query('rename', newName='renamed'))['documentChanges']
    assert changes[0]['textDocument']['version'] == version
    assert [e['range']['start']['character'] for e in changes[0]['edits']] == [24, 54], changes
    for name in ('x', 'fn', 'not valid', 'value', ''):
        await query('rename', error=-32602, newName=name)
    await edit('mod a { pub fn g()->u8{1} } use a::*; fn f|()->u8{2} fn run()->u8{g()}', valid=True)
    await query('rename', error=-32602, newName='g')
    await edit('fn f(x:u8) -> u8 ensures { result ≡ x } { x| }', valid=True)
    assert await query('prepareRename') is None
    await query('rename', error=-32602, newName='a')
    await edit('fn f() { let nu|mber = 1u32; }', valid=True)
    assert 'number: u32' in str(await query('hover'))
    assert (await query('rename', newName='n'))['documentChanges'][0]['edits'][0]['newText'] == 'n'
    await edit(MODEL + 'fn f() -> u8 { let c = make(); c.va|lue }', valid=True)
    edits = (await query('rename', newName='inner'))['documentChanges'][0]['edits']
    assert [e['range']['start']['line'] for e in edits] == [1, 3, 8, 9], edits
    await edit('enum E { A|, B }\nfn m(e:E)->u8 {match e { E::A=>0, E::B=>1 }}\nfn a()->E{E::A}', valid=True)
    edits = (await query('rename', newName='First'))['documentChanges'][0]['edits']
    assert [e['range']['start']['line'] for e in edits] == [0, 1, 2], edits
    await edit('struct P| { x:u8 }\nimpl P { fn new()->Self { Self { x:0 } }}\nfn f() -> P { P::new() }', valid=True)
    edits = (await query('rename', newName='Point'))['documentChanges'][0]['edits']
    assert [e['range']['start']['line'] for e in edits] == [0, 1, 2, 2], edits
    await edit('struct P{x|:u8}\nfn demo(p:P)->u8 { let P{x:a}=p; a }', valid=True)
    refs = await query('references', context={'includeDeclaration': False})
    assert [r['range']['start'] for r in refs] == [pos(1, 25)], refs
    await edit('struct P{x|:u8}\nfn demo(x:u8)->P {P{x}}', valid=True)
    refs = await query('references', context={'includeDeclaration': False})
    assert [r['range']['start'] for r in refs] == [pos(1, 20)], refs
    await query('rename', error=-32602, newName='other')
    await edit('enum Choice { First, Second }\nfn f(){ Choice::| }')
    items = await complete()
    assert {'First', 'Second'} <= items.keys() and 'call_once' not in items, items
    await edit('fn f(x: u8) -> u8 { let va|lue = x; value + }')
    assert await query('prepareRename') is None
    await query('rename', error=-32602, newName='new_name')
    await request('shutdown')
    send('exit')
    assert await server.wait() == 0


if __name__ == '__main__':
    asyncio.run(run(sys.argv[1:], exercise))
