# Verification

A clean compiler check doesn't establish a postcondition. In the [warehouse example](./warehouse.md), `dispatch` calls `post` but passes the old stock to `record`. Both values have type `Stock`. The contract says the receipt must account for the shipment.

Use `proof` to investigate obligations and `verify` to request a formal result. Both run locally with the [optional proof environment](./installation.md). Neither writes the workspace, builds an executable or runs the program.

```sh
./lsp/dev.py --workspace examples/warehouse proof --params '{"target":"dispatch"}'
./lsp/dev.py --workspace examples/warehouse verify --params '{"unit":"warehouse"}'
```

## Read the result

Check `alternatives[].status` for **each** proposal, including `current` when checking disk. For a structural [edit](./agents.md#plan-a-structural-edit), check `proof.status` when proof work was requested and ran. A successful tool call is not a successful verification.

| Status | What it establishes |
| --- | --- |
| `trial_passed` | The diagnostic trials passed. No checked theorem or program verdict follows from a trial. |
| `typed_theorems` | `verify` completed the library theorem and typing checks. There was no program verdict. |
| `mir_verdict` | `verify` completed the required stages, including a MIR verdict for each selected program. `mir_verdicts` counts those verdicts. |
| `not_verified` | A stage didn't pass. Inspect the first failing stage, not just later `blocked` dependents. |
| `invalid` | Static analysis failed or a required program entry point is missing. Check `diagnostics`. |
| `protected` | The proposal changed written contracts or they couldn't be compared. |
| `unsupported` | The build or crate configuration isn't covered by the proof plan. |
| `unavailable` | The check couldn't complete. See `reason` for a missing runtime, integrity failure, resource limit or lost focus declaration. |

Only interpret a verdict count together with the overall status. Some units can succeed before another fails. A failure to prove a claim is not a counterexample.

For `not_verified`, look at `stages[].unit`, `stage`, `status`, `log` and `goals`. A goal can include its function, hypotheses, relevant clauses, notes and an example `proof_template`. These are extracted from bounded compiler reports. Check `truncated` and `goals_limited`; even an empty goal list doesn't imply success. A `without_proofs` stage is a separate diagnostic probe when a handwritten script obscures the goals. It cannot reverse the original rejection.

## Select what to check

By default both tools cover all units selected at launch. `unit` selects one unambiguous crate name **and its dependencies**, not its callers. Only `proof` takes `target`: a name, exact path or snapshot ID. It focuses the returned written contracts and selects the owning unit and its dependencies. The trial still covers that whole scope, so other functions can fail. `limit` and `offset` page the contract and diagnostic lists, not the verification itself.

`verify` obtains contracts, then theorems, with interfaces for shared dependencies. Libraries undergo theorem typing. Programs need `main` and a MIR verdict linking their theorem with dependency and SDK theorems. `proof` runs theorem trials instead; it can diagnose a caller using a callee's contracts even if the callee's trial fails.

## Replay a preview

Use the [same edit format](./agents.md#compare-changes-without-writing) as `preview`. A `candidate` is a guard, not a saved patch: resend the original `snapshot` and `edits`. For named `alternatives`, put `candidate` beside `name` and `edits` on each alternative, not at the top level. Changes outside the selected scope can be rejected, including edits to a file shared with an unselected unit.

This checks a corrected receipt without saving it. The byte range comes from the inspected source, so the Unicode contract above it doesn't affect the calculation.

```sh
python3 - <<'PY'
import json, subprocess

def call(tool, **params):
    cmd = ["./lsp/dev.py", "--workspace", "examples/warehouse", tool, "--params", "-"]
    return json.loads(subprocess.check_output(cmd, input=json.dumps(params), text=True))

info = call("inspect", target="dispatch", sites=True)
site, = [s for s in info["sites"]["results"]
         if s["part"] == "expression" and s["text"] == "record(s, serial)"]
start, end = site["bytes"]
edit = dict(file=info["entity"]["file"], start=start, end=end,
            expected=site["text"], text="record(after, serial)")
params = dict(snapshot=info["snapshot"], edits=[edit])
choice = call("preview", **params)["alternatives"][0]
if choice["status"] != "checked":
    raise SystemExit(choice)
result = call("verify", **params, candidate=choice["candidate"])
print(json.dumps(result["alternatives"][0], ensure_ascii=False, indent=2))
PY
```

A stale snapshot or candidate calls for a new inspection and preview. A candidate can read inputs the baseline didn't, such as a newly referenced module. It doesn't identify temporary proof scripts or a verification policy.

### Try a proof script

Both tools accept `proofs`: 1–64 distinct, whole-file overlays with `file` and `text`, plus optional exact `expected` text for an existing file. Supply `snapshot` even for proof-only changes. Use project-relative `.antt` paths under a selected package's `proofs/` directory. New scripts are allowed. The same overlays apply to every alternative. `specs/`, `lemmas/`, `proofs/Impls.antt` and `proofs/Impls/` are protected contract inputs, not replaceable scripts.

## Evidence and limits

- The result depends on the pinned Rattle compiler and frontend, SDK theorems, checked Linux logic and AnTT. The worker checks the proof environment against its pin and uses captured inputs in a separate sandbox. The analysis SDK interfaces and layouts must match the proof SDK, even when reusing a cached verdict. It accepts no project-supplied compiled proof products. The axiom policy is `deny` with an empty allowlist; `axioms_refused` is not a pass. See [security](../SECURITY.md) and [architecture](./architecture.md).
- The checks cover the selected model and its contracts, not the adequacy of the specification, API compatibility, behavior preserved relative to the old source, machine code or a test configuration. Written-contract protection compares source text and owners, including function headers. It doesn't compare the meaning of expanded contracts. Custom logic, additional SDK interfaces, nonempty axiom lists and unsupported build options can prevent verification.
- `environment` identifies the pinned environment. `inputs_sha256` covers the uploaded files, including temporary scripts: in sorted path order, hash each UTF-8 path and then its file bytes, each prefixed by its own 8-byte big-endian byte length. Non-trial stages need a successful compiler exit and a nonempty artifact; `sha256` records its digest.
- A live MCP process can reuse one complete successful verification trace for the same environment, scope, input digest and ordered stage commands. It rechecks the environment and never mixes cached and fresh stages. Look for `reused` on stages. Trials and failed checks aren't cached. Separate CLI launches don't share a trace. A [plan replay](./agents.md#before-a-client-applies-a-plan) still requires the original request and `plan_id`, even on a proof cache hit.
