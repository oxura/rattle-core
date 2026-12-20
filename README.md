# <img src="docs/mark.svg" width="36" height="36" alt=""> rattle-lsp

[![CI](https://github.com/oxura/rattle-lsp/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/oxura/rattle-lsp/actions/workflows/ci.yml)
[![Rattle revision](https://img.shields.io/badge/Rattle-3237c14-187b75)](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56)
[![License](https://img.shields.io/badge/license-Apache--2.0-555)](LICENSE)

A language server and semantic toolkit for Rattle, written in Rattle. Compiler-backed code intelligence, structural editing, and formal verification for developers and AI agents.

Use [LSP](docs/lsp.md) for completion, navigation and diagnostics as you type. Use [JSON or MCP](docs/agents.md) to trace a dependency, preview alternatives and request a checked edit plan. **The client decides whether to apply it.**

## Quick start

**Linux x86-64 with AVX2**, Python 3.11+, curl, Bash and bubblewrap with working user namespaces. The [installer](docs/installation.md) checks the archive and runs a compiler probe. No compiler download or proof cache is needed for everyday analysis.

```sh
curl -fsSL https://github.com/oxura/rattle-lsp/releases/download/v0.1.0/install.sh | bash
```

From a Rattle project with `src/main.rt` or `src/lib.rt`:

```sh
~/.local/bin/rattle-lsp diagnostics --workspace .
~/.local/bin/rattle-lsp search --workspace . --params '{"kind":"function"}'
```

Launch `rattle-lsp --stdio --workspace .` for an editor or `rattle-lsp mcp --workspace .` for an agent. See [manual installation and source builds](docs/installation.md) or [remote use and other platforms](docs/platforms.md).

## A shipment that never leaves the ledger

The [warehouse](examples/warehouse/src/main.rt) has eight items on hold and ten already shipped. Dispatching three should leave five on hold and thirteen shipped. **The program type-checks, but the receipt still says eight and ten.**

`dispatch` computes the updated stock. The journal reads the wrong version:

```diff
     let after = post(s, qty);
-    record(s, serial)
+    record(after, serial)
```

```sh
git clone --depth 1 --branch v0.1.0 https://github.com/oxura/rattle-lsp.git
cd rattle-lsp
export PATH="$HOME/.local/bin:$PATH"
python3 examples/warehouse/demo.py --server rattle-lsp
rattle-lsp setup-proof  # optional, several GiB of local storage
python3 examples/warehouse/demo.py --server rattle-lsp --verify
```

The original leaves two postconditions open. The replacement gets a `mir_verdict` under the same contracts, without writing a source file. [Replay the investigation](docs/warehouse.md) or [read what the verdict covers](docs/verification.md).

## How it fits together

The [server](lsp/) builds against the [Rattle compiler](language/rattle/) in this repository. The source tree also includes [AnTT](language/antt/) and the [x86 model](language/x86-model/). The standalone server package does not include these source trees.

```mermaid
flowchart LR
  E[Editor · LSP] --> P[Rattle compiler sessions]
  A[CLI and MCP] --> P
  P --> I[Semantic index]
  I --> L[Navigation and diagnostics]
  I --> C[Context and impact]
  I --> B[Isolated preview]
  B --> D[Client edit plan]
  V[Optional AnTT checks] -.-> D
```

[Architecture](docs/architecture.md) · [Installation and compatibility](docs/installation.md) · [Roadmap](docs/roadmap.md) · [Contributing](CONTRIBUTING.md) · [Changelog](CHANGELOG.md)

Independent project, not affiliated with Anthropic. [Rattle](https://github.com/anthropics/rattle) is an unaudited research preview. Use trusted inputs only. The server itself is built without proofs. See [security and trust boundaries](SECURITY.md).

[Apache-2.0](LICENSE) · [Notices](NOTICE)
