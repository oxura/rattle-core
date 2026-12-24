# <img src="docs/rattle-core.png" width="100%" alt="Rattle Core — compiler, UI SDK and language server">

[![CI](https://github.com/oxura/rattle-core/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/oxura/rattle-core/actions/workflows/ci.yml)
[![Android SDK 0.2.0-rc.8](https://img.shields.io/badge/Android_SDK-0.2.0--rc.8-126e65)](https://github.com/oxura/rattle-core/releases/tag/android-v0.2.0-rc.8)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache_2.0-48555b)](LICENSE)

**Write native Android apps in [Rattle](language/rattle/).** Build a signed ARM64 debug APK without a Gradle project. Use the same compiler frontend for editor diagnostics, semantic search and checked edit plans.

**[AI agents: start with AGENTS.md](AGENTS.md)** · [Install the SDK](#quick-start) · [Run Atlas](examples/atlas/) · [Benchmarks](ports/android/bench/) · [Editor setup](docs/lsp.md)

**New in rc.8:** The native Android host presented one startup buffer instead of two in both test apps. In [Level](ports/android/bench/level.rt), the median time from Reset to the next app buffer was **14.40 ms** for Rattle, **31.79 ms** for Java Views, **30.65 ms** for Kotlin Views and **32.91 ms** for Compose. Five runs each on a 120 Hz x86-64 emulator. First presentation did not improve against the previous Rattle build. [Raw data, startup and input timings](ports/android/bench/#native-startup-and-input).

[Try Forma](https://github.com/oxura/rattle-core/releases/download/android-v0.2.0-rc.8/forma-example-0.2.0-rc.8.zip), a multi-file ledger with SQLite, budgets and transfers. [Trace a button to its handler](docs/agents.md#task-discovery), test the model on Linux or [replay a regression](docs/agents.md#replay-a-regression) on a disposable Android device.

## From an edit to a signed APK

**18.8 ms** for a visible label change in [Level](ports/android/bench/level.rt). The Compose build took **37.8×** as long in this run.

| Warm watch build | Rattle | Java Views | Kotlin Views | Kotlin Compose |
| :--- | ---: | ---: | ---: | ---: |
| Edit → signed debug APK | **18.8 ms** | 196.1 ms | 567.0 ms | 710.8 ms |

These build and scrolling results use SDK **rc.5**. Build times are medians of five edits per app on Linux, Core i7-11700. Resident Rattle compiler vs. continuous Gradle with the Kotlin daemon. Excludes clean builds, installation and launch. [Both Gradle configurations, raw samples and reproduction steps](ports/android/bench/#edit-to-signed-apk).

## Atlas · a trip planner in Rattle

Browse six destinations, plan a trip, search notes offline and refresh the forecast. The [five Rattle modules](examples/atlas/) cover UI, navigation, SQLite, HTTP and Android device requests. The SDK supplies the native host and platform adapters.

[![Atlas on Android: browsing destinations, editing a trip and seeing the saved itinerary](examples/atlas/screens.png)](examples/atlas/)

**[Download the example source and images](https://github.com/oxura/rattle-core/releases/download/android-v0.2.0-rc.8/atlas-example-0.2.0-rc.8.zip)** · [Build and run](examples/atlas/#run-it) · [Compare the Compose implementation](ports/android/bench/atlasCompose/)

| Atlas, sustained scrolling | Rattle · GLES | Kotlin Compose |
| :--- | ---: | ---: |
| Presented frames/s | **119.93–119.94** | 101.87–103.46 |
| P95 frame interval | **8.52–8.56 ms** | 16.77–16.80 ms |
| App CPU, % of one core | **6.81–6.84%** | 12.16–12.83% |
| Memory after saving a trip, PSS | **24.7–24.9 MiB** | 35.1–37.2 MiB |
| Host GPU busy, system-wide | 4.41–4.88% | **3.08–3.17%** |

Two 31-second runs per app on a **120 Hz x86-64 Android emulator**, not an ARM phone. Rattle used less process CPU but the host GPU was busier. [Method, variability and limitations](ports/android/bench/#atlas-on-android).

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
