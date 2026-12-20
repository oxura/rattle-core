# Warehouse: a receipt for the wrong stock

The [warehouse example](../examples/warehouse/src/main.rt) type-checks with no diagnostics. A shipment still produces a receipt with the wrong counts.

## Try the investigation without the answer

Give a fresh agent access to **only** the warehouse project, not this walkthrough or the replay script. From the checkout root, create a disposable workspace and configure its MCP client to run the command below:

```sh
case_dir=$(mktemp -d)
(cd examples/warehouse && cp -R BUILD.bazel src proofs "$case_dir/")
./lsp/dev.py mcp --workspace "$case_dir"
```

Use this task, without naming the faulty function or the expression:

> Three items have shipped. A warehouse that started with eight held and ten sent should now report five held and thirteen delivered. The receipt is wrong, but the program type-checks. Trace the error, propose the smallest correction without changing the API, contracts, dependencies or proof files, and obtain a MIR verdict. Return the evidence and edit plan. Do not apply it.

In the original blind investigation the solver received the symptom, not the cause. The following walkthrough makes the checks reproducible without requiring a particular agent or model.

## Run the walkthrough

From a [prepared checkout](installation.md), run:

```sh
python3 examples/warehouse/demo.py
```

With the optional [proof tools](verification.md) installed, run:

```sh
python3 examples/warehouse/demo.py --verify
```

The [script](../examples/warehouse/demo.py) uses Python's standard library and talks to `./lsp/dev.py` over MCP. Use `--server` to choose another trusted launcher, for example `--server rattle-lsp` if it is on your `PATH`. The script replays a known diagnosis. It makes no LLM calls and does not ask the server to invent a fix. It resolves the edit site on each run, checks the proposed change and replays the plan without writing it. A failed check exits nonzero.

## Follow the stock

`main` starts with 4 free, 8 held and 10 sent. It calls `dispatch(initial, 3, 27)` and returns the receipt's `delivered` field. Its postcondition requires 13.

[Inventory](../examples/warehouse/src/inventory.rt) moves the quantity from `held` to `sent`. The [journal](../examples/warehouse/src/journal.rt) copies the supplied stock into a receipt. In `dispatch`, look at which stock reaches the journal:

```rust
let after = post(s, qty);
record(s, serial)
```

`Stock` is `Copy`. Passing `s` to `post` leaves `s` available, and `post` returns the new stock in `after`. For the call in `main`, the field assignments give these values:

| Receipt field | Source | `record(s, serial)` | `record(after, serial)` |
| --- | --- | ---: | ---: |
| `serial` | dispatch serial | 27 | 27 |
| `remaining` | free stock | 4 | 4 |
| `open` | held stock | 8 | 5 |
| `delivered` | sent stock | 10 | 13 |

These values follow from the source. The walkthrough does not execute a warehouse binary.

## Run the interactive example

The [desktop example](../examples/warehouse-ui/src/desk.rt) uses the same [inventory module](../examples/warehouse/src/inventory.rt) as the investigation. It calls `try_post` instead of the deliberately broken `dispatch`. The library accepts any `u8` quantity: zero, an excessive quantity or an overflowing shipment total must leave **all** stock fields unchanged. The UI keeps a session log in memory. Nothing here applies the proposed edit to the original program.

On Linux x86-64, use the [source SDK](installation.md) and run the following from the repository root. The first build downloads a checksum-pinned [RPUI revision](https://github.com/avias8/rpui/tree/ae40c408f9b067586773701397634d4dff2b9502) and the [Inter license](https://github.com/rsms/inter/blob/e3a3d4c57d5ecc01453a575621882a384c1995a3/LICENSE.txt). Subsequent builds use the cached inputs. No second compiler or Bazel installation is needed.

```sh
cd examples/warehouse-ui
./build.sh --test    # six upstream frames and the warehouse interaction tests, no display needed
./build.sh           # also requires a C compiler, pkg-config and SDL3 development files (3.2+)
./build/desk
```

Type `3` and press Enter. Expect 5 held and 13 shipped. Try `6` next: the totals and log must not change. Tab and Shift+Tab move focus; Enter or Space activates a button. Reset batch restores the opening stock and clears the log. Ctrl+Q exits. The CPU renderer uses an ASCII glyph atlas. The [SDL bridge](../examples/warehouse-ui/sdl.c) receives local window events and presents RGB frames. No unauthenticated X server or TCP listener is needed.

From the repository root, after either build:

```sh
./lsp/dev.py diagnostics --workspace . --target //examples/warehouse-ui:desk
./lsp/dev.py verify --workspace examples/warehouse --target //:inventory  # optional proof environment
```

A `typed_theorems` result covers the inventory library only. The RPUI code, desktop program, SDL bridge and linked executable are **not proved**. `build.sh` keeps RPUI's Apache-2.0 license and NOTICE and the Inter SIL OFL 1.1 license alongside the atlas in `build/`. These optional components do not ship in the standalone server.

## Repeat the queries by hand

These Bash commands use the [JSON CLI](agents.md) for the same operations. Enter the requested values from your own responses, without JSON quotes. Keep the workspace unchanged between calls.

```bash
warehouse() {
    ./lsp/dev.py --workspace examples/warehouse "$1" --params - | python3 -m json.tool --no-ensure-ascii
}
warehouse diagnostics <<<'{}'
read -rp 'snapshot: ' snapshot
```

Check for `status: checked` and `total: 0`. Pin the remaining requests to that disk snapshot. Use the `id` of the compiler-backed `dispatch` function from `results`:

```bash
warehouse search <<JSON
{"snapshot":"$snapshot", "query":"dispatch", "kind":"function"}
JSON
read -rp 'dispatch id: ' target
```

```bash
warehouse impact <<JSON
{"snapshot":"$snapshot", "target":"$target"}
JSON
warehouse inspect <<JSON
{"snapshot":"$snapshot", "target":"$target", "sites":true}
JSON
read -rp 'expression token for the s in record: ' expression
```

`impact.confirmed` identifies `main` as a direct caller. That establishes call resolution, not what the caller will return. In `sites.results`, find the expression `record(s, serial)`. Choose the `s` expression whose `bytes` lie **inside that call**, not the one in `post(s, qty)`. Copy its `expression` token. These ranges are half-open UTF-8 byte offsets, not editor columns. The request uses the token, not offsets.

### Optional: see the failed postconditions

Skip this step without the proof tools. Otherwise, ask for a trial on the unchanged snapshot:

```bash
warehouse proof <<JSON
{"snapshot":"$snapshot", "target":"$target"}
JSON
```

In `alternatives[0]`, expect `not_verified`. The rejected `trial` stage reports two goals for `dispatch`:

- `returns-clause-unnamed-3`: `result.open + qty ≡ s.held`
- `returns-clause-unnamed-4`: `result.delivered ≡ s.sent + qty`

Compare the `post-after` and `record` hypotheses. `post-after` describes the updated stock, but `record` uses `s = args.s`. The goal notes give a smaller counterexample than `main`: with 1 held, 0 sent and quantity 1, `post` produces 0 held and 1 sent. The receipt still reports 1 open and 0 delivered. A failed trial alone need not mean a program is wrong; here the field values explain both failures.

### Request one expression change

Use `level=check` for static checks or `level=verify` to require verification of the candidate. Keep the signatures, written contracts, dependencies and proof files intact.

```bash
level=check
warehouse edit <<JSON
{
  "snapshot": "$snapshot",
  "changes": [{"target":"$target", "part":"expression", "expression":"$expression",
               "expected":"s", "text":"after"}],
  "constraints": {"preserve_api":true, "no_new_dependencies":true, "require":"$level"}
}
JSON
```

Look for `status: ready`, `applied: false` and a single edit in `src/main.rt` at the inspected argument. The preview should have no diagnostics, unchanged written contracts, no changed interfaces and no added dependencies. In `check` mode `proof` is null. In `verify` mode, check `interface`, `contracts`, `theorem` and `typing` for `inventory`, then `contracts`, `theorem` and `verdict` for `warehouse`. Require one MIR verdict and no reported axioms. That verdict concerns the proposed source, not the original file.

To replay, send the same request with the returned `plan_id` as another top-level field. Do not reuse IDs from another checkout or a different verification level. If the snapshot is stale, start again with `diagnostics`.

## What to trust

The script checks the requested edit against the plan, recomputes `proposal_sha256` over the plan and `plan_id` over the receipt without that field, and compares the replay with the original response. It checks the input files again, including any recorded absent paths, and hashes the proposed output in memory. In proof mode it also recomputes the trial and candidate input digests. Proof artifacts stay with the verifier; the script checks the reported stage evidence, not the artifact bytes themselves.

These checksums are not signatures. Use a trusted launcher and [proof environment](verification.md). Static checks do not establish the postconditions, and a MIR verdict does not establish the behavior of a compiled executable. The server sees disk files, not unsaved buffers. The demo takes no write lock and never publishes a change. A client that applies a plan must meet the [edit client requirements](agents.md), including locking, checking for unsaved work, replaying the approved plan, comparing all inputs and atomically replacing the file with the checked output.
