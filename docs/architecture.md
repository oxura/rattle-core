# From source files to a checked edit

The editor and agent endpoints use the same analysis code, not the same live buffers. Each launcher invocation owns a process. A CLI call starts fresh; an MCP session can reuse a project across calls. No daemon, database, model or network service is required.

## Project selection

[dev.py](../lsp/dev.py) produces a read-only plan. For a plain directory, the roots are `lib.rt` and/or `main.rt` at the top level or under `src/`. If both forms of one root exist, resolve the ambiguity with a manifest. A binary can depend on the local library.

For a `BUILD.bazel` package, the launcher reads literal `rattle_library`, `rattle_binary` and `program_test` declarations. It follows `deps` in dependency order and supplies trusted SDK interfaces. Use `--workspace` at the repository root and repeat `--target //package:name` to select particular roots. Without targets, the launcher considers the package's declarations and looks for a surrounding Bazel workspace for sibling packages. It does not execute Bazel, Starlark, macros or generators. This is not a general Bazel evaluator. Unsupported proof configuration can block verification even when analysis works.

In a checkout or Android SDK, point `--workspace` at the directory created by `rattle new`. With top-level `rattle.toml` and `main.rt`, no `BUILD.bazel` and no explicit targets, the launcher checks `main.rt` as the `app` library with `core`, `std` and `ui`. The manifest cannot select SDK paths. Source builds generate interfaces from the [UI declarations](../sdk/ui/BUILD.bazel) on demand. The Android kit checks and mounts the same precompiled UI interfaces used by its APK builder. This supports analysis, not proofs. The standalone language-server release has no Android SDK and keeps the plain-directory rules.

On Linux the launcher passes the plan through a memory-backed descriptor. The sandbox sees the selected repository read-only at `/workspace`; a target selection is **not** a filesystem access boundary. The [Windows Android host](platforms.md#windows-android-host) uses a temporary plan file and maps the same virtual paths without OS isolation. Self-analysis (`./lsp/dev.py diagnostics --workspace lsp`) also mounts compiler interfaces built by `./lsp/dev.py build` from [the in-tree compiler](../language/rattle/compiler/). These are build inputs, not project files discovered by scanning the workspace.

## Analysis and invalidation

- [project.rt](../lsp/src/project.rt) manages units, compiler sessions, input tracking, overlays and diagnostic routing. It loads modules through the compiler. Unsaved LSP buffers take precedence over disk in that process. Agent calls observe disk, not an editor's private buffers.
- [semantic.rt](../lsp/src/semantic.rt) obtains resolved items and typed body facts from the upstream driver, resolver and type checker. [recovery.rt](../lsp/src/recovery.rt) can repair incomplete text for editor queries. A recovery suggestion is not a proof of resolution in the original source.
- [catalog.rt](../lsp/src/catalog.rt) and [impact.rt](../lsp/src/impact.rt) map compiler facts to snapshot-local entities and dependencies. Missing facts, possible edges, truncation and confirmed references have different meanings. An incomplete graph cannot establish the absence of callers.
- [preview.rt](../lsp/src/preview.rt) and [delta.rt](../lsp/src/delta.rt) compare a candidate against its baseline. Unaffected units may be reused; changing a dependency can force downstream work. This is not a promise of statement-level incremental checking. Manifest changes may require a new process.

## Evidence and writes

[edit.rt](../lsp/src/edit.rt) checks proposed changes against selected sites, the baseline and the requested policy. [proof.rt](../lsp/src/proof.rt) can ask [proof_host.py](../lsp/proof_host.py) to run the upstream prover on an isolated candidate. The host restricts stages and arguments, checks input identity and enforces limits. The engine does not implement a second prover.

A plan is a proposal, not a lock, authorization or digital signature. Recheck the snapshot, candidate, policy and complete file preconditions immediately before a write. Only a cooperating client can protect unsaved editor changes and serialize writers. See the [agent contract](agents.md), [verification scope](verification.md) and [security policy](../SECURITY.md).
