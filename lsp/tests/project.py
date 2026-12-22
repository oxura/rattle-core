"""Run with python3 tests/project.py ./dev.py --stdio."""

import asyncio
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from stdio import pos, run, transport

VALUE = 'pub fn value() -> u8 { 7 }\n'
BOOL = 'pub fn value() -> bool { true }\n'
CALL = 'use math::value as fetch;\npub fn answer() -> u8 { /* 𝕏 */ fetch() }\n'


def library(root, name, deps, text):
    package = root / name
    src = package / 'src'
    src.mkdir(parents=True)
    (package / 'BUILD.bazel').write_text(
        f'rattle_library(name = "{name}", deps = ["//library/std", {deps}])\n')
    (src / 'lib.rt').write_text(text)
    return src


async def exercise(server, root, api, caller):
    _, send, _, request = transport(server)
    published = {}

    def record(params):
        published[params['uri']] = params

    async def symbols():
        # A request following the notification observes the complete diagnostic batch.
        return await request('workspace/symbol', {'query': ''}, on_diagnostics=record)

    def errors():
        return {uri: event['diagnostics'] for uri, event in published.items() if event['diagnostics']}

    def document(path):
        return {'uri': path.as_uri()}

    def open_file(path, text):
        send('textDocument/didOpen', {'textDocument': {
            **document(path), 'version': 1, 'languageId': 'rattle', 'text': text,
        }})

    def change(path, version, text):
        send('textDocument/didChange', {'textDocument': {**document(path), 'version': version},
                                        'contentChanges': [{'text': text}]})

    def disk_event(kind):
        send('workspace/didChangeWatchedFiles', {'changes': [{**document(api), 'type': kind}]})

    await request('initialize', {'rootUri': root.as_uri(), 'capabilities': {}})
    send('initialized', {})
    assert any(s['name'] == 'value' and s['location']['uri'] == api.as_uri() for s in await symbols())
    assert not errors(), errors()
    open_file(caller, CALL)
    await symbols()
    assert not errors(), errors()
    column = len(CALL.splitlines()[1].split('fetch')[0].encode('utf-16-le')) // 2
    query = {'textDocument': document(caller), 'position': pos(1, column + 1)}
    definition = await request('textDocument/definition', query)
    assert definition and definition['uri'] == api.as_uri(), definition
    assert definition['range']['start'] == pos(0, 7), definition
    hover = await request('textDocument/hover', query)
    assert 'fn value() -> u8' in str(hover), hover
    refs = await request('textDocument/references', {
        **query, 'context': {'includeDeclaration': True}})
    assert {api.as_uri(), caller.as_uri()} <= {r['uri'] for r in refs}, refs
    assert await request('textDocument/prepareRename', query) is None  # alias is not the public API
    changes = await request('textDocument/rename', {
        'textDocument': document(api), 'position': pos(0, 8), 'newName': 'count'})
    # The alias and its use do not change, only import and declaration identifiers.
    assert {uri: [e['range']['start'] for e in edits] for uri, edits in changes['changes'].items()} == {
        api.as_uri(): [pos(0, 7)], api.with_name('lib.rt').as_uri(): [pos(1, 13)],
        caller.as_uri(): [pos(0, 10)]}, changes

    # A public signature edit must invalidate an unedited caller in another crate.
    open_file(api, BOOL)
    await symbols()
    assert set(errors()) == {caller.as_uri()}, errors()
    error = errors()[caller.as_uri()][0]
    assert 'u8' in error['message'] and 'bool' in error['message'], error
    assert error['range']['start'] == pos(1, column), error
    assert published[caller.as_uri()]['version'] == 1
    assert 'fn value() -> bool' in str(await request('textDocument/hover', query))
    await request('textDocument/rename', {
        'textDocument': document(api), 'position': pos(0, 8), 'newName': 'count'}, error=-32602)
    disk_event(2)
    await symbols()
    assert set(errors()) == {caller.as_uri()}, errors()
    change(api, 2, 'pub fn value() -> u8 { true }\n')
    await symbols()
    assert set(errors()) == {api.as_uri()}, errors()
    assert published[api.as_uri()]['version'] == 2
    assert errors()[api.as_uri()][0]['range']['start'] == pos(0, 23)
    send('textDocument/didClose', {'textDocument': document(api)})
    await symbols()
    assert not errors(), errors()

    # Deletion must be an explicit load error, not success or a stale type error.
    api.unlink()
    disk_event(3)
    await symbols()
    owner = api.with_name('lib.rt').as_uri()
    assert 'api.rt' in errors()[owner][0]['message'], errors()
    assert errors()[owner][0]['range']['start'] == pos(0, 4), errors()
    api.write_text(BOOL)
    disk_event(1)
    await symbols()
    assert set(errors()) == {caller.as_uri()}, errors()
    api.write_text(VALUE)
    disk_event(2)
    await symbols()
    assert not errors(), errors()

    # Changing a module declaration adds and then retires the closed child.
    app = caller.with_name('lib.rt')
    (app.parent / 'extra.rt').write_text('fn wrong() -> u8 { true }\n')
    open_file(app, app.read_text() + 'mod extra;\n')
    await symbols()
    assert set(errors()) == {app.with_name('extra.rt').as_uri()}, errors()
    change(app, 2, app.read_text())
    await symbols()
    assert not errors(), errors()
    await request('shutdown')
    send('exit')
    assert await server.wait() == 0


async def app_buffers(server, main, source, broken):
    _, send, _, request = transport(server)
    doc = {'uri': main.as_uri()}
    published = []

    async def diagnostics(version):
        await request('workspace/symbol', {'query': 'App'}, on_diagnostics=published.append)
        event = published[-1]
        assert event['uri'] == doc['uri'] and event['version'] == version, event
        return event['diagnostics']

    def change(version, text):
        send('textDocument/didChange', {'textDocument': {**doc, 'version': version},
                                        'contentChanges': [{'text': text}]})

    await request('initialize', {'rootUri': main.parent.as_uri(), 'capabilities': {}})
    send('initialized', {})
    send('textDocument/didOpen', {'textDocument': {
        **doc, 'version': 1, 'languageId': 'rattle', 'text': source,
    }})
    assert not await diagnostics(1)
    change(2, broken)
    error, = await diagnostics(2)
    assert 'bool' in error['message'] and 'Reply' in error['message'], error
    prefix = 'fn edit(reply: ui::Reply) { reply.ru'
    change(3, source + prefix + ' }\n')
    await diagnostics(3)
    items = await request('textDocument/completion', {
        'textDocument': doc, 'position': pos(source.count('\n'), len(prefix))})
    assert any(item['label'] == 'run' for item in items), items
    change(4, source)
    assert not await diagnostics(4)
    await request('shutdown')
    send('exit')
    assert await server.wait() == 0


async def android(root):
    workspace = root / 'my-app'
    subprocess.run([Path(__file__).resolve().parents[2] / 'rattle', 'new', workspace], check=True)
    command = [arg for arg in sys.argv[1:] if arg != '--stdio']
    command.extend(['--workspace', workspace])

    def query(operation):
        return json.loads(subprocess.check_output([*command, operation], timeout=15))

    fresh = query('diagnostics')
    assert fresh['status'] == 'checked' and fresh['total'] == 0, fresh
    proof, = query('verify')['alternatives']
    assert proof['status'] == 'unsupported' and not proof['stages'], proof

    main = workspace / 'main.rt'
    source = main.read_text() + '\n'
    broken = source + 'pub fn incorrect() -> bool { ui::Reply::QUIET }\n'
    await run([*command, '--stdio'], lambda server: app_buffers(server, main, source, broken))
    main.write_text(broken)
    error, = query('diagnostics')['results']
    assert (error['unit'], error['file'], error['category']) == ('app', 'main.rt', 'type'), error
    assert 'bool' in error['message'] and 'Reply' in error['message'], error

    # Use the same nested module layout as the project CLI, with the SDK
    # interface available in the child rather than only in main.rt.
    main.write_text(source + 'mod logic;\n')
    (workspace / 'logic.rt').write_text('pub mod slider;\n')
    (workspace / 'logic').mkdir()
    slider = workspace / 'logic/slider.rt'
    slider.write_text('pub fn response() -> bool { ui::Reply::QUIET }\n')
    error, = query('diagnostics')['results']
    assert (error['unit'], error['file'], error['category']) == ('app', 'logic/slider.rt', 'type'), error
    slider.write_text('pub fn response() -> ui::Reply { ui::Reply::QUIET }\n')
    assert query('diagnostics')['total'] == 0


async def main():
    with tempfile.TemporaryDirectory(prefix='rattle project λ ') as directory:
        root = Path(directory)
        (root / 'MODULE.bazel').touch()
        math = library(root, 'math', '', 'mod api;\npub use api::value;\n')
        app = library(root, 'app', '"//math",', 'mod caller;\npub use caller::answer;\n')
        api = math / 'api.rt'
        api.write_text(VALUE)
        caller = app / 'caller.rt'
        caller.write_text(CALL)
        await run([*sys.argv[1:], '--workspace', directory, '--target', '//app'],
                  lambda server: exercise(server, root, api, caller))
        await android(root)


if __name__ == '__main__':
    asyncio.run(main())
