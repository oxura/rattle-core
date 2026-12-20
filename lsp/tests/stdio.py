"""Run with python3 tests/stdio.py <server> [args...]."""

import asyncio
import itertools
import json
import sys

DOC = {"uri": "file:///sample.rt"}
SOURCE = """pub fn id(x: u8) -> u8
    ensures { result ≡ x }
{ x }
fn run() -> u8 { /* 𝕏 */ id(7) }
"""
SHADOW = """fn scope() {
    let x = 1;
    {
        let x = 2;
        let inner = x;
    }
    let outer = x;
    let text = "x"; /* x */ // x
}
"""


def pos(line, character):
    return {"line": line, "character": character}


def locations(result):
    if isinstance(result, dict):
        result = [result]
    starts = []
    for location in result:
        assert location["uri"] == DOC["uri"], location
        start = location["range"]["start"]
        starts.append((start["line"], start["character"]))
    return sorted(starts)


def transport(server):
    ids = itertools.count(1)

    def write(body):
        header = ("Content-Type: application/vscode-jsonrpc; charset=utf-8\r\n"
                  f"content-length: {len(body)}\r\n\r\n")
        server.stdin.write(header.encode("ascii") + body)

    def send(method, params=None, **fields):
        message = {"jsonrpc": "2.0", "method": method, **fields}
        if params is not None:
            message["params"] = params
        write(json.dumps(message, ensure_ascii=False).encode("utf-8"))

    async def receive():
        await server.stdin.drain()
        header = await server.stdout.readuntil(b"\r\n\r\n")
        fields = dict(line.split(b":", 1) for line in header.lower().strip().splitlines())
        body = await server.stdout.readexactly(int(fields[b"content-length"]))
        message = json.loads(body.decode("utf-8"))
        assert message["jsonrpc"] == "2.0", message
        return message

    async def request(method, params=None, error=None, on_diagnostics=None):
        key = "init-λ" if method == "initialize" else next(ids)
        send(method, params, id=key)
        reply = await receive()
        while on_diagnostics and reply.get("method") == "textDocument/publishDiagnostics":
            on_diagnostics(reply["params"])
            reply = await receive()
        assert reply["id"] == key, reply
        if error is not None:
            assert reply["error"]["code"] == error, reply
            return
        assert "result" in reply, reply
        return reply["result"]

    return write, send, receive, request


async def exercise(server):
    write, send, receive, request = transport(server)

    async def query(feature, point=None, **params):
        if point is not None:
            params["position"] = point
        return await request("textDocument/" + feature, {"textDocument": DOC, **params})

    async def diagnostics(version):
        event = await receive()
        assert event["method"] == "textDocument/publishDiagnostics", event
        params = event["params"]
        assert params["uri"] == DOC["uri"], event
        if version is not None:
            assert params["version"] == version, event
        return params["diagnostics"]

    initialized = await request("initialize", {
        "processId": None, "rootUri": None,
        "capabilities": {"textDocument": {"publishDiagnostics": {"versionSupport": True}}},
    })
    sync = initialized["capabilities"]["textDocumentSync"]
    if isinstance(sync, dict):
        sync = sync["change"]
    assert sync in (1, 2), sync
    send("initialized", {})
    write(b'{"jsonrpc":')
    failure = await receive()
    assert failure["id"] is None and failure["error"]["code"] == -32700, failure

    send("textDocument/didOpen", {"textDocument": {
        **DOC, "languageId": "rattle", "version": 1, "text": SOURCE,
    }})
    assert await diagnostics(1) == []
    other = {"uri": "file:///other.rt"}
    send("textDocument/didOpen", {"textDocument": {
        **other, "languageId": "rattle", "version": 1, "text": "fn id_other() {}\n",
    }})
    event = await receive()
    assert event["params"]["uri"] == other["uri"] and not event["params"]["diagnostics"], event
    matches = await request("workspace/symbol", {"query": "ID"})
    assert {(s["name"], s["location"]["uri"]) for s in matches} == {
        ("id", DOC["uri"]), ("id_other", other["uri"])
    }, matches
    send("textDocument/didClose", {"textDocument": other})
    assert (await receive())["params"]["uri"] == other["uri"]
    assert await request("workspace/symbol", {"query": "other"}) == []

    # The astral character takes two UTF-16 units. The i is at column 26, not 25 or 28.
    call = pos(3, 27)
    assert locations(await query("definition", call)) == [(0, 7)]
    hover = await query("hover", call)
    contents = str(hover["contents"])
    assert "fn id(x: u8) -> u8" in contents and "ensures" in contents and "result ≡ x" in contents, hover
    for include, expected in [(False, [(3, 26)]), (True, [(0, 7), (3, 26)])]:
        refs = await query("references", call, context={"includeDeclaration": include})
        assert locations(refs) == expected, refs
    symbols = await query("documentSymbol")
    assert {"id", "run"} <= {item["name"] for item in symbols}, symbols
    items = await query("completion", pos(3, 26))
    if isinstance(items, dict):
        items = items["items"]
    assert "id" in {item["label"] for item in items}, items

    previous = SOURCE

    async def change(version, text):
        nonlocal previous
        edit = {"text": text}
        if sync == 2:
            edit["range"] = {"start": pos(0, 0), "end": pos(previous.count("\n"), 0)}
        send("textDocument/didChange", {
            "textDocument": {**DOC, "version": version}, "contentChanges": [edit],
        })
        previous = text
        return await diagnostics(version)

    assert await change(2, SHADOW) == []
    for use, declaration in [((4, 20), (3, 12)), ((6, 16), (1, 8))]:
        assert locations(await query("definition", pos(*use))) == [declaration]
        refs = await query("references", pos(*use), context={"includeDeclaration": True})
        assert locations(refs) == [declaration, use], refs

    errors = await change(3, "fn bad() { let x = ; }\nfn okay() {}\n")
    assert any(d["range"]["start"]["line"] == 0 for d in errors), errors
    symbols = await query("documentSymbol")
    assert "okay" in {item["name"] for item in symbols}, symbols
    assert await change(4, "fn okay(){let x=1;}   \n") == []
    edits = await query("formatting", options={"tabSize": 4, "insertSpaces": True})
    assert edits and all("newText" in e and "range" in e for e in edits), edits

    # Both inputs parse. Only the compiler can distinguish their return types.
    mismatch = await change(5, "fn test() -> u8 { true }\n")
    assert any("u8" in d["message"] and "bool" in d["message"] for d in mismatch), mismatch
    assert await change(6, "fn test() -> u8 { 1 }\n") == []

    # A change list addresses consecutive states, not the original snapshot.
    send("textDocument/didChange", {
        "textDocument": {**DOC, "version": 7}, "contentChanges": [
            {"range": {"start": pos(0, 0), "end": pos(0, 0)}, "text": '// "𝕏"\r\n'},
            {"range": {"start": pos(1, 18), "end": pos(1, 19)}, "text": "false"},
        ],
    })
    errors = await diagnostics(7)
    assert any(d["range"]["start"]["line"] == 1 and "bool" in d["message"] for d in errors), errors
    send("textDocument/didChange", {
        "textDocument": {**DOC, "version": 6}, "contentChanges": [{"text": ""}],
    })
    assert locations(await query("definition", pos(1, 4))) == [(1, 3)]
    await request("unknown/request", {}, error=-32601)
    modules = """mod left { pub fn value() -> u8 { 1 } }
mod right { pub fn value() -> u8 { 2 } }
fn both() -> u8 { left::value() + right::value() }
"""
    send("textDocument/didChange", {
        "textDocument": {**DOC, "version": 8}, "contentChanges": [{"text": modules}],
    })
    assert await diagnostics(8) == []
    for use, definition in [(24, (0, 18)), (41, (1, 19))]:
        assert locations(await query("definition", pos(2, use))) == [definition]
    # Close with an outstanding diagnostic so re-publishing stale errors fails.
    send("textDocument/didChange", {
        "textDocument": {**DOC, "version": 9}, "contentChanges": [{"text": "fn f() { let x = ; }"}],
    })
    assert await diagnostics(9)
    send("textDocument/didClose", {"textDocument": DOC})
    assert await diagnostics(None) == []
    assert await request("shutdown") is None
    send("exit")
    code = await server.wait()
    assert code == 0, code


async def run(command, scenario):
    server = await asyncio.create_subprocess_exec(
        *command, stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
    )
    try:
        await asyncio.wait_for(scenario(server), timeout=20)
    finally:
        if server.returncode is None:
            server.kill()
            await asyncio.wait_for(server.wait(), timeout=2)


if __name__ == "__main__":
    asyncio.run(run(sys.argv[1:], exercise))
