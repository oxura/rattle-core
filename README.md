# <img src="docs/mark.svg" width="36" height="36" alt=""> rattle-lsp

[![CI](https://github.com/oxura/rattle-lsp/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/oxura/rattle-lsp/actions/workflows/ci.yml)
[![Rattle revision](https://img.shields.io/badge/Rattle-3237c14-187b75)](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56)
[![License](https://img.shields.io/badge/license-Apache--2.0-555)](LICENSE)

A language server and semantic toolkit for Rattle, written in Rattle. Compiler-backed code intelligence, structural editing, and formal verification for developers and AI agents.

Use [LSP](docs/lsp.md) for completion, navigation and diagnostics as you type. Use [JSON or MCP](docs/agents.md) to trace a dependency, preview alternatives and request a checked edit plan. **The client decides whether to apply it.**

## Quick start

On **Linux x86-64 with AVX2**, install Python 3.11+, Git, curl and bubblewrap. The [build](docs/installation.md) downloads a pinned, unofficial toolchain. No Bazel or compiler bootstrap is required.

```sh
git clone https://github.com/oxura/rattle-lsp.git
cd rattle-lsp
./setup.sh && ./dev.py build
./dev.py search --workspace examples/warehouse --params '{"query":"dispatch"}'
```

For an editor, run `./dev.py --stdio --workspace .` from this checkout. For a local agent, run `./dev.py mcp --workspace examples/warehouse`. Both speak over standard input and output.

## A shipment that never leaves the ledger

The [warehouse](examples/warehouse/src/main.rt) has eight items on hold and ten already shipped. Dispatching three should leave five on hold and thirteen shipped. **The program type-checks, but the receipt still says eight and ten.**

`dispatch` computes the updated stock. The journal reads the wrong version:

```diff
     let after = post(s, qty);
-    record(s, serial)
+    record(after, serial)
```

```sh
python3 examples/warehouse/demo.py           # trace the call and preview the edit
./setup-proof.sh                            # optional, large verification inputs
python3 examples/warehouse/demo.py --verify  # check both versions with Rattle and AnTT
```

The original leaves two postconditions open. The replacement gets a `mir_verdict` under the same contracts, without writing a source file. [Replay the investigation](docs/warehouse.md) or [read what the verdict covers](docs/verification.md).

## How it fits together

```mermaid
flowchart TD
  E[Editor · LSP] --> P[Project and source overlays]
  A[Agent · JSON or MCP] --> P
  P --> S[Rattle compiler sessions]
  S --> I[Semantic index and diagnostics]
  I --> L[Editor responses]
  I --> C[Search, context and impact]
  C --> B[Isolated preview]
  B --> D[Edit plan for client review]
  B --> V[Optional Rattle and AnTT checks]
  V --> D
```

[Architecture](docs/architecture.md) · [Installation and compatibility](docs/installation.md) · [Contributing](CONTRIBUTING.md) · [Changelog](CHANGELOG.md)

Independent project, not affiliated with Anthropic. [Rattle](https://github.com/anthropics/rattle) is an unaudited research preview. Use trusted inputs only. The server itself is built without proofs. See [security and trust boundaries](SECURITY.md).

[Apache-2.0](LICENSE) · [Notices](NOTICE)
