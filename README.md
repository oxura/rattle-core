# <img src="docs/mark.svg" width="36" height="36" alt=""> rattle-lsp

[![CI](https://github.com/oxura/rattle-lsp/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/oxura/rattle-lsp/actions/workflows/ci.yml)
[![Rattle revision](https://img.shields.io/badge/Rattle-3237c14-187b75)](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56)
[![License](https://img.shields.io/badge/license-Apache--2.0-555)](LICENSE)

Write a native Android app in Rattle, check it with the same compiler frontend your editor uses, and build an ARM64 APK without a Gradle project. This repository includes the [language](language/rattle/), [UI library](sdk/ui/), Android cross-compiler and a language server written in Rattle.

Use [LSP](docs/lsp.md) for completion, navigation and diagnostics as you type. Use [JSON or MCP](docs/agents.md) to trace a dependency, preview alternatives and request a checked edit plan. **The client decides whether to apply it.**

## Android · release candidate

<img src="docs/pulse.png" width="222" alt="Pulse activity log with a weekly total over a mountain trail"> <img src="docs/studio.png" width="420" alt="Print studio on Android in light and dark modes">

The Android kit is **experimental** and separate from the published language server below. [Build the candidate](docs/installation.md#move-the-android-sdk-to-another-machine) or obtain a trusted installer and the matching archive. Put both files in the same directory. The standard templates build without the Android NDK.

```sh
# Linux x86-64
python3 -ISB install-android.py --setup
export PATH="$HOME/.local/bin:$PATH"
```

```powershell
# Windows x64, PowerShell (ZIP beside the installer)
py -3 -ISB install-android.py --setup
$env:Path = "$env:LOCALAPPDATA\Rattle\bin;$env:Path"
```

```sh
# Either host
rattle new trail --template pulse
cd trail
rattle check
rattle build apk
rattle run android --hot
```

Log a ride in [Pulse](examples/pulse.rt), then change its goal while it runs. Try `--template depot` for [50,000 interactive rows and a form](examples/depot.rt), `--template studio` for a [print designer](examples/studio.rt) or [Atlas](examples/atlas/) for SQLite and device integration. [UI composition](docs/platforms.md#designing-a-scene) · [Signing and hot reload](docs/installation.md#create-an-android-app) · [Platform limits](docs/platforms.md#android-apps-experimental).

Both kits require AVX2 and 64-bit Python 3.11+. Linux needs bubblewrap. The [Windows kit](docs/installation.md#windows-x64-android-kit) uses native executables without WSL or a sandbox. Use only trusted projects. For APKs, install Java 17+ with `keytool` and the [Android command-line tools](https://developer.android.com/tools/sdkmanager). Run `doctor --install-android` inside a project to include any optional dependencies. `check` and `lsp` need neither a device nor Android tools.

## Language server · v0.1.0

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
