# <img src="docs/rattle-core.png" width="100%" alt="Rattle Core — compiler, UI SDK and language server">

[![CI](https://github.com/oxura/rattle-core/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/oxura/rattle-core/actions/workflows/ci.yml)
[![Android SDK 0.2.0-rc.8](https://img.shields.io/badge/Android_SDK-0.2.0--rc.8-126e65)](https://github.com/oxura/rattle-core/releases/tag/android-v0.2.0-rc.8)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache_2.0-48555b)](LICENSE)

**Write Android apps in [Rattle](language/rattle/), from business logic to UI.** Run `rattle build apk` for a signed ARM64 debug APK without a Gradle project. The same compiler powers editor navigation, semantic search and checked edits for AI agents.

[Quick start](#quick-start) · [**AI agents: start here**](AGENTS.md) · [Atlas example](examples/atlas/) · [Editor setup](docs/lsp.md) · [Benchmark data](ports/android/bench/rc.8.json)

## Android benchmarks · rc.8

**12.4 ms from a label edit to a signed APK.** For the same change in [Level](ports/android/bench/level.rt), Gradle continuous builds took **16×** as long with Java Views, **45.5×** with Kotlin Views and **57.2×** with Jetpack Compose.

| Level · median of five | Rattle | Java Views | Kotlin Views | Compose |
| :--- | ---: | ---: | ---: | ---: |
| Edit to signed APK, ms | **12.4** | 199.0 | 564.1 | 709.0 |
| First frame, ms | **121** | 124 | 123 | 131 |
| Slider move, ms | 7.38 | 7.14 | **7.06** | 23.54 |
| Reset, ms | **14.40** | 31.79 | 30.65 | 32.91 |
| Memory (PSS), MiB | **17.46** | 19.79 | 19.75 | 22.76 |

[Warm builds](ports/android/bench/#edit-to-signed-apk) used the resident Rattle compiler and Gradle with the Kotlin daemon on Linux (Core i7-11700). The timer stops when the signed debug APK is ready, before installation or launch.

On a **120 Hz Android 11 x86-64 emulator**, Rattle’s native host used **23.3% less memory** than Compose. Compose took **3.19×** as long to present the next frame after a slider move and **2.29×** after Reset. Both Views apps responded slightly sooner to the slider. [Frame timings](ports/android/bench/#native-startup-and-input) can include press feedback before the action finishes.

### Search and navigation

[Parcel search](ports/android/bench/#parcel-journey) found 2,475 matches in 50,000 labels. Rattle scanned them in **102 µs**. The Java Views, Kotlin Views and Compose apps took **21.9×**, **26.5×** and **73×** as long. This measures selection only: Rattle stores row IDs instead of string references. Both Views apps showed feedback sooner.

<details>
<summary>Parcel search and navigation · three runs per app</summary>

| Median | Rattle | Java Views | Kotlin Views | Compose |
| :--- | ---: | ---: | ---: | ---: |
| Scan 50,000 labels, µs | **102** | 2,238 | 2,701 | 7,447 |
| Find → next frame, ms | 19.43 | **4.38** | 6.10 | 46.62 |
| Open details, ms | **25.18** | 29.01 | 32.60 | 34.00 |
| Next parcel, ms | **16.41** | 29.17 | 32.75 | 29.50 |
| Back to results, ms | **10.68** | 19.94 | 26.37 | 21.19 |

This test uses Rattle’s Java host on the same emulator. Navigation times end at the next app frame. The runner separately verifies each result, from opening Parcel 42 to returning to the filtered list.

</details>

### ARM64 code generation

Counting bytes above a threshold in a 1,024-byte buffer took **403 instructions** with Rattle’s direct backend. Rust emitted code that executed **2,166** instructions (**5.37×** as many). These are [QEMU traces for one loop](ports/android/bench/#arm64-code-generation), not timings. Some short inputs took more instructions than in rc.7.

## Atlas · a trip planner in Rattle

Browse six destinations, plan a trip, search notes offline and refresh the forecast. The [five Rattle modules](examples/atlas/) cover UI, navigation, SQLite, HTTP and Android device requests. The SDK supplies the native host and platform adapters.

[![Atlas on Android: browsing destinations, editing a trip and seeing the saved itinerary](examples/atlas/screens.png)](examples/atlas/)

**[Download the example source and images](https://github.com/oxura/rattle-core/releases/download/android-v0.2.0-rc.8/atlas-example-0.2.0-rc.8.zip)** · [Build and run](examples/atlas/#run-it) · [Compare the Compose implementation](ports/android/bench/atlasCompose/)

| Atlas · sustained scrolling | Rattle · GLES | Kotlin Compose |
| :--- | ---: | ---: |
| Presented frames/s | **119.55–119.69** | 116.33–117.02 |
| P95 frame interval | 8.54–8.55 ms | 8.58–8.63 ms |
| P99 frame interval | **8.68–8.73 ms** | 16.68–16.73 ms |
| Gaps over 12.5 ms | **1–6** | 81–104 |
| App CPU, one core | **6.50–6.84%** | 15.53–15.98% |
| PSS after saving a trip | **23.3–26.4 MiB** | 38.1–38.5 MiB |
| Host GPU busy, system-wide | 6.78–9.55% | 6.50–6.99% |

Two 31-second runs per app on the 120 Hz x86-64 emulator. Rattle used **57.7% less app CPU** and **35.1% less memory** on average. The host GPU was busier on average, and its counters include other processes. These runs don’t measure phone battery life. [Method and individual runs](ports/android/bench/#atlas-on-android).

## Quick start

Use the [Android SDK prerelease](https://github.com/oxura/rattle-core/releases/tag/android-v0.2.0-rc.8) on **Linux x86-64 or Windows x64** with AVX2 and Python 3.11+. Linux needs bubblewrap and user namespaces. For APKs, [set up Java 17+ and Android command-line tools](docs/installation.md#install-the-android-sdk). The starter apps need no NDK; Atlas and Lighttable use the NDK for their platform integrations.

**Linux**

```sh
curl -fLO https://github.com/oxura/rattle-core/releases/download/android-v0.2.0-rc.8/install-android.py
python3 -ISB install-android.py --setup
export PATH="$HOME/.local/bin:$PATH"
```

**Windows · PowerShell**

```powershell
Invoke-WebRequest https://github.com/oxura/rattle-core/releases/download/android-v0.2.0-rc.8/install-android.py -OutFile install-android.py
py -3 -ISB install-android.py --setup
$env:Path = "$env:LOCALAPPDATA\Rattle\bin;$env:Path"
```

**On either host**, create [Pulse](examples/pulse.rt), the activity tracker in the banner:

```sh
rattle new trail --template pulse
cd trail
rattle check
rattle build apk
```

Find the signed debug APK in `build/`. With an authorized ARM64 device (Android 8.0+), run `rattle run android --hot`. Change the `150 min goal` label in `main.rt` and save to [reload the model in place](docs/installation.md#hot-reload-on-android). For editing and type-checking alone, omit `--setup` and stop after `rattle check`.

[Offline install](docs/installation.md#move-the-android-sdk-to-another-machine) · [Windows notes](docs/installation.md#windows-x64-android-kit) · [Build from source](docs/installation.md#build-from-source) · [Platform support](docs/platforms.md)

## Code intelligence for developers and agents

Run `rattle lsp` in an app directory for completion, navigation, references, rename and diagnostics. The separate [rattle-lsp v0.2.0](https://github.com/oxura/rattle-core/releases/tag/v0.2.0) is a Linux server for non-Android projects. [CLI/JSON and MCP](docs/agents.md) let an agent trace a dependency, compare alternatives and request an edit plan. **Only the client applies changes.**

[Try Forma](https://github.com/oxura/rattle-core/releases/download/android-v0.2.0-rc.8/forma-example-0.2.0-rc.8.zip), a multi-file SQLite ledger. [Trace a button to its handler](docs/agents.md#task-discovery), run the model tests on Linux or [replay a regression](docs/agents.md#replay-a-regression) on a disposable Android device.

### A bug the type checker accepts

The [warehouse](examples/warehouse/src/main.rt) ships three items. The receipt still reports eight held and ten shipped instead of five and thirteen. Both stock values have the right type, but the journal receives the old one:

```diff
     let after = post(s, qty);
-    record(s, serial)
+    record(after, serial)
```

The original leaves two postconditions open. The candidate obtains a `mir_verdict` with the same contracts. [Replay the investigation](docs/warehouse.md) with the optional Rattle/AnTT proof environment. This checks the selected program's intermediate representation, **not an Android binary**. [What a verdict covers](docs/verification.md).

```mermaid
flowchart LR
    App[App + UI library] --> Front[Rattle frontend]
    Front --> ARM[ARM64 code generation] --> APK[Android APK]
    Host[Android host] --> APK
    Front --> Index[Semantic index]
    Index --> Editor[Editor / LSP]
    Index --> Agent[CLI / MCP]
    Agent --> Plan[Candidate edit]
    Plan --> Proof[Optional Rattle + AnTT checks]
```

[Architecture](docs/architecture.md) · [Roadmap](docs/roadmap.md) · [Contributing](CONTRIBUTING.md) · [Security](SECURITY.md) · [Changelog](CHANGELOG.md)

Rattle Core is an independent project based on [Anthropic's Rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56), not an official Anthropic distribution. Use trusted projects only. [Apache-2.0](LICENSE) · [Third-party notices](NOTICE)
