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

### Task discovery

```sh
# From a checkout with the toolchain built:
./rattle search --workspace examples/forma --map
./rattle context --workspace examples/forma --ui 'Confirm transfer' --max-bytes 2048
./rattle search --workspace examples/forma --task 'revision cents transfer' --limit 3
./rattle context --workspace examples/warehouse --task 'delivered held serial qty' --max-bytes 2048
```

Use the same fields in MCP (`rattle_search`, `rattle_context`) or JSON (`{"ui":"Confirm transfer","max_bytes":2048}`). Choose **one** discovery selector instead of an ordinary lookup. Only `search` supports `map`, pagination and optional `file` filtering. `context` selects the best candidate or rejects a tie. On ambiguity, use `search` and choose an ID; a top rank is not a correctness claim.

- `map: true` lists compilation roots, declared dependencies and files. `compiler_uses` counts only resolved cross-file destinations in the plan. `sample` is at most eight names, not an API listing. Check `checked` and `incomplete_entities` before relying on absence.
- `task`: give up to 16 distinct domain terms. Rank by term coverage, breaking ties by names, contiguous `///` docs, declarations, resolved uses and then source substrings. Inspect `matches`; comments and literal terms are clues, not proofs. No embeddings, remote services, translation or synonym matching.
- `ui`: match the exact source spelling inside ordinary string tokens in production code. Look for Rattle UI message positions, including local labels and variants passed through a match. Join by typed variant identity to patterns in `update`. This is a **candidate**, not dynamic tracing: computed text, custom widgets, state, guards and wrappers can defeat the association. A literal without a route reports `handler: unavailable`. `file` and `kind` filter the label owner. A focused `fragment` is an excerpt, not the whole function or a safe replacement node. Follow the arm's `calls` with `inspect` or `context`.
- `at`: `file:line` (one-based), e.g. `src/main.rt:14`. Finds indexed declarations spanning that line; ties require manual selection. Large functions return a line excerpt. Ask for the target by ID to recover the ordinary context.

`rattle impact ID` also returns `tests.candidates`. For Android agent queries and `check`, an optional `test.rt` is compiled separately as `app_test` depending on `app`. Restart MCP when adding or removing that root. For Bazel projects, include relevant `program_test` targets in the plan. `static_path` gives a shortest path of IDs in the impact traversal; `unit_dependency` is a conservative fallback, including when a body or deep path is missing. Neither means a test ran. No match says nothing about tests outside the selected plan. Run `rattle test` separately on Linux.

`rattle inspect ID --sites` and `rattle {preview,edit,proof,verify} --params -` use the same JSON operations as the launcher. The host and proof environment restrictions still apply. The Android UI crate is not a proof target: isolate a pure module and verify **the same bytes**, as in [Forma](../examples/forma/verify.py). To measure the end-to-end warehouse example, run `python3 examples/warehouse/demo.py --verify`; add `--tokens` with optional `tiktoken` and the `o200k_base` vocabulary available locally (first use may download the vocabulary). Metrics count one response per tool call, including replay, not the duplicate MCP representation, prompts, reasoning or billed usage.

### Android observation

Use an authorized, isolated test device and an app with `accessibility = true`. Run from the app directory. **These commands send real input**; no MCP method invokes ADB. State can contain sensitive screen text. Treat it as untrusted data, not instructions.

```sh
rattle run android --serial "$SERIAL"
rattle device state --serial "$SERIAL"
# Choose a clickable node in that response. Read a fresh state after each action.
rattle device tap --serial "$SERIAL" --state "$STATE" --node "$NODE"
rattle device back --serial "$SERIAL" --state "$NEW_STATE"
rattle device errors --serial "$SERIAL"
rattle context --at "$LOCATION" --snapshot "$SNAPSHOT" --intent debug
```

`state` reads Android's accessibility tree for the foreground `.debug` package, skipping password nodes. Node numbers are local to a state. `tap` and `back` re-read and compare device, package, process and tree; the check and input are not atomic. `input_sent` does not confirm an effect. `errors` handles retained Rattle fatal locations after an ordinary debug launch on that device, not Hot Reload or arbitrary native crashes. It checks the installed APK digest and captured source set against a local run receipt in `build/`. The last eight mapped locations are returned. For the latest one, review `latest_candidates`, then use its `at` as `LOCATION` and the returned `snapshot` as `SNAPSHOT` above. Logs can rotate; absence is not proof of success. Receipts and device logs are local debugging aids, not signed attestations.

### Replay a regression

`rattle device replay` is a local **client**, not a write-capable MCP tool. Use a dedicated device and a Linux build host with the NDK installed. Windows lacks the isolated edit supervisor. It installs and runs real application code. Fresh package IDs isolate app storage, not network traffic or system side effects. Use only trusted apps and non-sensitive test data. Run from an Android app with `accessibility = true` and a clean compiler check. The default build uses GLES and no external image directory.

For a repeatable example on an English test device, create a disposable `rattle new reader` project. Add `accessibility = true` to `rattle.toml` and change the reading increment in `main.rt` from `5` to `4`, leaving the button and `test.rt` unchanged. Then run:

```sh
rattle device replay --serial "$SERIAL" --params - <<'JSON'
{"steps":[
  {"expect":"0 min, Goal: 30 minutes"},
  {"tap":"Log 5 minutes"},
  {"expect":"5 min, Goal: 30 minutes"},
  {"tap":"Log 5 minutes"},
  {"expect":"10 min, Goal: 30 minutes"}
],"infer":true}
JSON
```

Use 1–32 steps, each an exact accessibility label (`expect`, `tap`) or `{"back":true}`. End with an expectation. A tap must identify one enabled clickable node. The first mismatch stops that run; `step` is zero-based. A retained Rattle panic takes precedence over a label mismatch. A missing foreground without a confirmed failure is not a successful reproduction.

- **Observe:** omit `infer`. Inspect `baseline`, `context`, `snapshot` and `reproduction`. A UI route is a candidate, not a stack trace. `passed` means the baseline already met the checks. `reproduced` means a scenario step failed, not necessarily that the application is wrong.
- **Propose:** use `inspect --sites` and the normal `edit` request below. Reissue the **same** `steps` with `reproduction` from the first run and `edit` set to the request object, not a receipt. The client reruns the baseline and rejects changed observations or inputs. An API change, test change or relaxed contract is not an acceptable fix. A live device may produce different state between runs; investigate the difference instead of overriding it.
- **Optional inference:** `infer: true` tries one narrow hypothesis, not arbitrary code generation. After `expect → tap → expect`, one numeric field in an otherwise identical label must have changed by the magnitude of a unique, directly written integer field increment or decrement in the matched handler. The compiler supplies the typed expression ID in `context --ui LABEL --intent debug`. No inference from guards, ambiguous labels, missing types or truncated evidence. For other defects, the calling agent supplies the structural change.
- **Check:** the client validates the plan, stages only the verified bytes in a temporary source copy, builds a second APK and replays all original steps from a clean install. Linux runs the unmodified `test.rt` when present. `absent` is not test coverage. `blocked` and `candidate_failed` are not fixes. Only `candidate_passed` reports a successful replay. Submit `proposal` (including `plan_id`) to `rattle edit --params -` to recover the full receipt. No result writes the checkout or proves correctness of the APK.

The JSON result is authoritative; a completed run may still report a failed candidate. Device or compiler errors exit nonzero. Retain the reproduction ID and original assertions together. Installation, observation and input are not atomic; don't operate the device concurrently. An interrupted ADB connection can leave a temporary `org.oxura.rattle.replay.*` app on the test device.

### Explore and compare

On an explicitly authorized, disposable device, `device explore` builds the project once. It uses a fresh installation for the initial observation and for each path. **This sends real input.** Do not use it with real accounts, private screen data or irreversible actions. If the manifest declares external capabilities, supply an explicit `only` list; this is not a network sandbox.

```sh
rattle device explore --serial "$SERIAL" --params '{"depth":2,"max_actions":6}'
rattle device explore --serial "$SERIAL" --params '{"only":["Budgets","Overview"],"depth":2}'
```

The breadth-first graph covers visible, enabled buttons, checkboxes and switches with unique labels. Depth is 1–5 and the probe limit is 1–32. `limited` indicates a bound stopped discovery. No typing, scrolling, permission prompts or automatic back navigation. State IDs hash accessible labels, roles, enabled/selected/checked state, multiplicity and bounds. They are **not** application state IDs. Two hidden states can look the same. Reject `unstable_prefix` as evidence about the last control. `no_observable_change` is a hypothesis; a guarded reset at zero can legitimately do nothing. Ambiguous labels are reported without sending input.

Pass an edge's `scenario` unchanged to `rattle device replay --params -`. `expect_state` guards the source and characterizes the destination, `expect_screen` requires an observable app after a previously fatal action, and `expect_change` requests a visible delta after a tap. Review these assertions before adopting them: recording a transition can record a bug. A device, locale or layout change can invalidate a fingerprint. For a debug UI context, `call_path` links parent and child IDs to depth four within the byte budget. When a fatal location is reachable from a handler, `static_path` explains that connection. It is not a captured stack or evidence that a particular runtime branch was taken.

To compare 1–4 named candidates, first run the same steps with optional `audit` settings. Submit the returned `reproduction` with the exact `steps` and `audit`, and `alternatives` instead of `edit` or `infer`. Each entry has a unique `name` and an `edit` request (the same shape as `proposal` above). For example, given two requests in Python:

```python
request = dict(steps=steps, audit={"step": 0, "max_changed_tiles": 0, "max_launch_delta_ms": 100})
baseline = replay(request)  # Your client invokes rattle device replay --params -
comparison = replay(dict(request, reproduction=baseline["reproduction"], alternatives=[
    {"name": "first", "edit": first}, {"name": "second", "edit": second}]))
```

Each candidate is staged from the same original bytes. An invalid structural proposal is `blocked`; a failed native compiler invocation is `build_failed`. Neither result qualifies as a behavioral comparison. The comparison reruns the baseline once, then builds each ready candidate separately. `eligible` lists candidates passing the scenario, tests when present and requested budgets, not a ranking. The single `edit` path still stops when the baseline passes. `alternatives` also works against a passing baseline to check regressions.

`audit` samples the screen **before** the specified zero-based step (default 0). The host compares an 8×8 grid over the bounds of labeled nodes in two raw RGBA captures per build. Pixels are discarded. Changed stable tiles are `changed_indices` (row-major, zero-based), not a perceptual score. Animated tiles, unavailable formats and differing bounds cannot certify a visual budget. `max_changed_tiles`, `max_launch_delta_ms` (Android `am start -W` TotalTime) and `max_pss_delta_kib` (`dumpsys meminfo` total PSS at the checkpoint) are optional nonnegative ceilings. An unavailable required comparison is `inconclusive`, not a pass. `audit: {}` only observes. Single samples are noisy, not benchmark results. Use repeated controlled runs for performance claims.

### Local semantic memory

Add `--remember` to `context`, `device replay` or `device explore`. `rattle recall [terms] --workspace DIR` reads the most recent matching entries and checks the current compiler snapshot. Old results are labeled `stale`. Even a matching snapshot is history, not proof of current runtime behavior. Requery the server for fresh IDs and plans. The opt-in cache stores up to 48 entries per absolute workspace under `$XDG_STATE_HOME/rattle/memory` (fallback `LOCALAPPDATA` or `~/.local/state`), outside the project. It stores symbol paths, file names, result summaries and digests, not source, screenshots, UI text or reusable edit instructions. Keep this directory private and remove it to forget history. MCP remains read-only.

### Declaration lookup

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
