# Agent tools

The CLI and MCP expose the same nine operations. They read **saved files**, not [editor buffers](./lsp.md). Even `edit` returns a proposal; no tool writes the workspace.

## One call from the shell

From a checkout, try the [warehouse project](./warehouse.md):

```sh
./lsp/dev.py --workspace examples/warehouse diagnostics
./lsp/dev.py --workspace examples/warehouse search --params '{"query":"dispatch","kind":"function"}'
printf '%s\n' '{"target":"dispatch","sites":true}' |
  ./lsp/dev.py --workspace examples/warehouse inspect --params -
```

Use `rattle-lsp` in place of `./lsp/dev.py` with an installed launcher. All operations require `--workspace`; see [project selection](./lsp.md#choose-the-project) for `--target`. `--params` takes one JSON object, defaults to `{}`, or reads up to 1 MiB from stdin with `-`. Unknown and duplicate arguments are errors.

Read the JSON result on stdout. An invalid tool request returns `error` and a nonzero exit code. A successful call can report compiler errors, a blocked plan or a failed proof. **Check the result, not just the exit code.**

## MCP over stdio

Start `./lsp/dev.py --workspace examples/warehouse mcp` without `--stdio` (that flag selects LSP). For a harness using `mcpServers`, with the checkout as its working directory:

```json
{
  "mcpServers": {
    "rattle": {
      "command": "./lsp/dev.py",
      "args": ["--workspace", "examples/warehouse", "mcp"]
    }
  }
}
```

If the harness starts elsewhere, use absolute paths for both the launcher and the workspace. MCP uses one UTF-8 JSON-RPC message per line, not LSP framing. Incoming lines are limited to 1 MiB. Send `initialize` (protocol `2025-11-25` or `2025-06-18`), then `notifications/initialized`. Use `tools/list` for schemas. In `tools/call`, prefix the CLI name with `rattle_` and put the same object in `arguments`. For example, the request params for inspection are:

```json
{"name":"rattle_inspect","arguments":{"target":"dispatch","sites":true}}
```

Read `result.structuredContent` or parse the JSON in `result.content[0].text`. Check `result.isError` first: tool errors carry a text message instead. Protocol errors use JSON-RPC `error`.

## Keep calls on the same revision

- Pass the returned `snapshot` on subsequent calls, including page requests. It's required for `preview`, `edit` and proof requests with overlays or a `candidate`. On a stale snapshot or ID, query again and review the new inputs. Restart MCP after changing the build plan.
- A `target` is an entity `id`, an exact declaration `path` such as `warehouse::dispatch`, or a unique name. Prefer IDs from `search` or `inspect` when names collide. IDs and expression selectors belong to one snapshot. `edit` requires IDs.
- `unit` is a crate name, not a Bazel label. It selects scope for lookup, diagnostics and proofs; `preview` and `edit` take no `unit`. `file` paths are relative to the project root. `range` uses zero-based UTF-16 positions; `bytes`, `start` and `end` use half-open UTF-8 byte offsets.
- Except for `context` and `edit`, use `limit` (1–200, default 30) and `offset` (default 0). Follow `next_offset` in the relevant result, for example under `sites` or each alternative. Pagination limits the explanation, not the checks.

## Find declarations and callers

```sh
./lsp/dev.py --workspace examples/warehouse search --params '{"related":"dispatch","relation":"calls"}'
./lsp/dev.py --workspace examples/warehouse inspect --params '{"target":"dispatch"}'
./lsp/dev.py --workspace examples/warehouse context --params '{"target":"dispatch","intent":"implement"}'
./lsp/dev.py --workspace examples/warehouse impact --params '{"target":"dispatch","depth":2}'
```

From a development kit, `rattle search --workspace examples/warehouse dispatch` works on a plain Rattle project as well as an Android app. The directory defaults to the current one. Use the same `--workspace` for `rattle context ID --max-bytes 4096` and `rattle inspect ID`. Use the full launcher for explicit Bazel targets.

**`search`** matches `query` against names and paths, ignoring ASCII case. Exact matches come first, then substrings and finally all space-separated terms in any order in a qualified path. Each result includes the declaration name’s zero-based UTF-16 `range` as well as its byte offsets. Combine these filters:

- `source`: exact, case-sensitive text in an indexed declaration, including the body, written contracts and contiguous `///` documentation. Returns the first `match` per containing declaration (UTF-8 bytes and UTF-16 range). A literal can be a comment or string, not a compiler-confirmed relationship. Enclosing declarations can overlap. Narrow to `kind` or `file` as needed. This is not a search of unindexed files.
- `file`: exact workspace-relative input, including its extension. Rejects files outside the selected compilation plan.

- `kind`: `function`, `method`, `struct`, `enum`, `variant`, `field`, `trait`, `module`, `constant`, `static`, `type`, `macro` or `ghost`.
- `accepts` and `returns`: exact compiler display strings for any one parameter and the result of a function or method. Missing signatures are counted separately.
- `related`: find adjacent source declarations once each. `direction` defaults to `incoming` (callers); `outgoing` finds dependencies. Optionally restrict `relation` to `calls`, `dispatches`, `reads`, `writes`, `borrows`, `constructs`, `references` or `uses_type`. `direction` and `relation` require `related`.

**`inspect`** requires `target`. It returns `entity.id`, the written declaration, a signature when available, members and individual outgoing and incoming sites. An external dependency can have a path but no source ID. Set `sites: true` for editable nodes **instead** of the relationship list. An empty `sites.results` may mean there is no safe selector.

**`context`** requires `target`. It packs whole snippets, written contracts and local diagnostics into `max_bytes` of encoded result JSON (512–1,048,576; default 8,192). `intent` prioritizes the source (`understand`, default), dependencies before the body (`implement`), errors and the body (`debug`), or incoming users (`review`). Check `omitted` and `truncated`. It doesn't prove the contracts.

**`diagnostics`** reports compiler errors, including failed loads and dependencies. Optional `file` restricts results to a known input or missing path. For a load failure, `load_path` identifies the missing file; the range can point at its `mod` declaration or crate root. Check `status` and `coverage` before treating an empty page as a clean project.

**`impact`** requires `target`. `confirmed` lists compiler-resolved direct sites; `potential.results` traces possible downstream users up to `depth` (1–16, default 3). Check `interface_risk`, `related_units`, `depth_limited` and `unverified`. A direct edge establishes resolution, not a change in behavior or the runtime implementation of a trait call. Across these tools, `syntax`, `recovered` and `partial` evidence is weaker than `compiler`.

## Compare changes without writing

**`preview`** takes `snapshot` and either `edits` or `alternatives`, never both. Each of 1–8 alternatives has a distinct nonempty `name` and its own `edits`. All start from the same disk snapshot; edits don't accumulate between calls.

Supply 1–128 edits per proposal. Each needs `file` (a loaded `.rt` or `.rs` source) and `text`. Give both `start` and `end` in the original file, or omit both to replace it. Use equal offsets to insert. Ranges must lie on UTF-8 boundaries, not overlap or share a start. Optional `expected` must match the old text exactly.

Read `alternatives[]` for `candidate`, diagnostics, interface and dependency changes, and paged `events`. `protected` means written contracts changed, `errors` means compiler errors remain, and `incomplete` signals missing contract or interface comparisons. Even `checked` can include interface changes or unmatched sites. A diagnostic marked `not_observed` may be hidden by an earlier failure. No preview proves behavior.

**`proof`** runs diagnostic trials; **`verify`** requests theorem checks and, for programs, MIR verdicts. Both can check disk or replay the same `edits` and `candidate`. See [verification](./verification.md) for scopes, proof scripts and statuses.

## Plan a structural edit

**`edit`** takes `snapshot` and 1–16 non-overlapping `changes`. In the warehouse, `dispatch` computes `after` but records the original stock. This example uses `inspect` to get the ID, expression token and exact old text rather than guessing offsets:

```sh
python3 - <<'PY'
import json, subprocess

def call(tool, **params):
    cmd = ["./lsp/dev.py", "--workspace", "examples/warehouse", tool, "--params", "-"]
    return json.loads(subprocess.check_output(cmd, input=json.dumps(params), text=True))

info = call("inspect", target="dispatch", sites=True)
site, = [s for s in info["sites"]["results"]
         if s["part"] == "expression" and s["text"] == "record(s, serial)"]
change = dict(target=info["entity"]["id"], part=site["part"], expression=site["expression"],
              expected=site["text"], text="record(after, serial)")
result = call("edit", snapshot=info["snapshot"], changes=[change])
print(json.dumps(result, ensure_ascii=False, indent=2))
PY
```

Replace one node with a different, nonempty node, without surrounding trivia. `part` is `expression` (requires the `expression` token), `body` (include braces), or `declaration` (the whole offered node). A broken function may offer only a `written_repair` body. The replacement must still occupy that node in context, with the same declaration identity. All planned units must check cleanly. Written contract changes or an unavailable comparison always block the plan.

Optional `constraints`:

| Field | Default | Meaning |
| --- | --- | --- |
| `preserve_api` | `true` | Require comparable, unchanged compiler export interfaces. Disabling it doesn't disable contract checks. |
| `no_new_dependencies` | `false` | If enabled, reject new indexed dependencies (including includes) or incomplete dependency comparisons. |
| `require` | `check` | Static checks only. `trial` additionally requires successful diagnostic trials; `verify` requires formal checks across the plan. Neither accepts temporary proof scripts in `edit`. |

A `blocked` response has `reasons` and a null `plan`. Only `ready` offers edits. Review `preview`, `impact` and `proof` before accepting; `ready` with the default constraints is not a proof.

## Before a client applies a plan

There is no apply command. `applied` is false. A client that chooses to write must handle concurrent edits and preserve unrelated work:

1. Pin the reviewed `plan_id` from a trusted response. Lock the workspace against writers and reject dirty editor buffers. Keep the lock through the entire operation. Replay the **original** `edit` request with `plan_id` added. Stop on any error, drift or non-`ready` result.
2. Check both digests below. Validate **every** `provenance.files` entry, including untouched dependencies, build and proof inputs. Check paths stay within the project, any `resolved` link targets still match, and `before_sha256` matches the original bytes. Null means the path must remain absent.
3. Stage all outputs from those bytes. Follow `plan.edits` in descending offset order per file, checking every `expected` slice before replacement. Verify the output set and every `after_sha256` **before writing anything**.
4. Replace files atomically, never in place. Separate renames aren't a multi-file transaction. If the client cannot protect the whole batch against partial application, don't apply it. Check final hashes before releasing the lock.

For `sha256-sorted-compact-utf8-json-v1`, hash the decoded tool result, not the MCP envelope or printed JSON. Sort object keys recursively, keep array order and encode compact JSON as UTF-8 without ASCII escaping or a trailing newline. These are integrity checks, not signatures:

```python
import hashlib, json

def digest(value):
    text = json.dumps(value, sort_keys=True, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()

# For a ready result, both comparisons must hold.
proposal_ok = digest(result["plan"]) == result["provenance"]["proposal_sha256"]
record_ok = digest({k: v for k, v in result.items() if k != "plan_id"}) == result["plan_id"]
```
