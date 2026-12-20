# Editor setup

After [installation](./installation.md), point your editor's LSP client at the launcher. From a checkout, this starts a server for the [warehouse example](./warehouse.md):

```sh
./lsp/dev.py --workspace examples/warehouse --stdio
```

Use the absolute path to `lsp/dev.py` as the command and pass `--workspace`, the absolute project directory and `--stdio` as separate arguments if the editor starts elsewhere. The installed command is `rattle-lsp` with the same flags. Stdio is the default. The process waits for LSP messages, not shell commands. See [remote use](platforms.md#use-the-same-protocol-over-ssh) for file URI constraints.

Associate `*.rt` with the `rattle` language ID. The compiler can also load `.rs` modules in a Rattle project. Don't associate all Rust files with this server. It doesn't provide language services for `.antt` proof scripts or `BUILD.bazel`.

## Choose the project

- **Loose buffers:** omit `--workspace` to check only text the editor sends. Open buffers can supply modules to one another. Neither `rootUri` nor a file URI grants access to project files on disk.
- **Plain directory:** without a `BUILD.bazel`, the launcher looks for `lib.rt` and/or `main.rt` in the directory or its `src/` subdirectory. Two copies of the same root are ambiguous. If both a library and a program exist, the program depends on the library.
- **Bazel package:** the launcher reads top-level `rattle_library`, `rattle_binary` and `program_test` declarations in `BUILD.bazel`. It expects literal names, `.rt` roots and dependency lists. It doesn't run Bazel, expand macros or evaluate expressions. By default it selects the package's targets and their dependencies, looking for an enclosing Bazel workspace marker to resolve `//` labels.
- **Explicit targets:** set `--workspace` to the repository root and repeat `--target //package:name` as needed. Labels are relative to that root; there is no parent lookup in this mode. For the example, use `--workspace examples/warehouse --target //:warehouse`.

The server loads reachable modules, not every file under the root. An open file outside the selected crates can be checked as a separate root. Restart after changing targets, roots or build declarations. See [architecture](./architecture.md) for how the project is loaded.

## What the editor can request

| Feature | Behavior |
| --- | --- |
| Diagnostics | Pushes `textDocument/publishDiagnostics` for compiler errors, including load and dependency failures. Open documents carry their version. |
| Navigation | Go to definition, find references, hover for types and declarations, and list document or workspace symbols. Workspace search matches name substrings, ignoring ASCII case. |
| Completion and signature help | Completion triggers on `.` and `:`; signature help on `(` and `,`. Incomplete code can yield partial results. |
| Rename | `prepareRename` and `rename` for supported locals, fields, variants, structs, enums, functions and inherent methods. The server rechecks affected crates and returns a workspace edit. It uses versioned `documentChanges` when supported, otherwise `changes`. |
| Formatting | Whole-document Rattle formatting. An unchanged or unformattable document returns no edits. |

Rename can refuse `main`, trait methods, aliases, shorthand fields, possible name capture, uses in contracts or macros, and code it cannot check. Navigation can fall back to local syntax; declarations available only through compiled interfaces may have no source location. The client applies edits. No LSP request writes the workspace or runs proofs.

For example, open `src/main.rt` in the warehouse project and jump from `post` to its definition in `src/inventory.rt`. A clean diagnostics list won't tell you whether `dispatch` returns the promised receipt. Use [verification](./verification.md) for that question.

## Client protocol

Use JSON-RPC 2.0 over stdio with `Content-Length` in UTF-8 bytes (up to 32 MiB per incoming body, 16 KiB of headers). Send `initialize` then `initialized`; finish with `shutdown` then `exit`. This is a subset of LSP, with UTF-16 positions and incremental sync (`change: 2`).

Send `didOpen` with full text and an integer version. Each `didChange` must increase the version. Ranges use zero-based lines and UTF-16 code units, not bytes. Each change addresses the result of the preceding one; omitting `range` replaces the whole text. Stale versions and invalid batches are ignored.

Open text shadows disk until `didClose`. For external changes, send `workspace/didChangeWatchedFiles` to refresh the current project; the server doesn't register a watcher. The [agent tools](./agents.md) run separately and see saved files only.
