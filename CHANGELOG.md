# Changelog

## Android SDK 0.2.0-rc.8

- The native Android host processes pending resize, inset and redraw events before its first submission. Static Level and Catalog starts each presented one buffer instead of two in the [emulator trials](ports/android/bench/#native-startup-and-input). Time to first presentation did not improve in that run.
- Reuse up to 256 KiB of single-line alpha pixels per renderer, release them on low memory and keep transformed layouts separate. GLES checks shader compilation at program link and frees a failed program.
- A slider now consumes a motion sample once. The final position on release is still applied if no move delivered it. Replacing the active page or removing the control cancels the old capture.
- The ARM64 compiler can process in-place maps in 64-byte groups and avoid an unnecessary scalar tail when no loop temporary escapes. `TextList` indexes a shared prefix once and bounds capacity growth for sparse 16-bit row IDs.

## rattle-lsp 0.2.0

- [Search by task, source text, UI label or location](docs/agents.md#task-discovery). Use a project map to choose a target, then follow compiler-resolved calls within a byte budget. A ranked match is not evidence that a path executed.
- Inspect candidate tests, precise expression sites and the provenance of an edit plan. Replay it against the same snapshot before applying changes. The nine MCP operations remain read-only.
- The [standalone Linux installer](docs/installation.md#install-a-release) is independent of the Android kit. Use the kit for Android project discovery, app tests, device commands and APK builds.

## Android SDK 0.2.0-rc.7

- Build repeated vector literals and `extend_zeroed` with the Android allocator. Assertions and formatted panics use tracked source locations without linking Linux panic hooks. [Target limits](docs/platforms.md#android-standard-library).
- Run app model tests with `rattle test` on Linux. [Tempo](examples/tempo/) demonstrates declarative views, charts and editable notes.

- [Explore Android states and compare fixes](docs/agents.md#explore-and-compare). Generate guarded replay requests, trace static call paths, compare screen regions and process metrics, and optionally retain local semantic anchors.

- [Replay an Android regression](docs/agents.md#replay-a-regression) against an isolated baseline and a checked structural edit. Both use fresh installations, without updating the working project or its installed app.

- [Explore a project by task, UI label or runtime location](docs/agents.md#task-discovery). Inspect candidate tests and plan structural edits from the CLI. Observe a foreground Android debug app and send state-checked input with `rattle device`.

- [Forma](examples/forma/) now stores individual records in SQLite with separate currency balances, category budgets and streamed Android document import/export. The original synthetic benchmark is isolated from the new ledger. [Transfer proofs](examples/forma/verify.py) cover the pure function only.
- Use `rattle search`, `rattle inspect` and `rattle context` in an app. Find declarations by words, literal source, contracts or `///` documentation and distinguish textual matches from resolved references.
- Preview destinations on interactive drags, link elements across screens, stagger entrances and collapse headers. Native scenes support logical RTL layout, reusable themes and more keyboard types.
- Repair previously presented Vulkan images, prefetch nearby photos and trim idle textures. Run the [Forma comparison](docs/platforms.md#forma) on a dedicated Android device without root.
- Use APK v2 signing for local debug builds and a private close-notified pipe/file exchange for Hot Reload. Release signing is unchanged.
- Optimize portable Release models across modules and use NEON for eligible unsigned loops. [Compare ARM64 code generation](ports/android/bench/README.md#arm64-code-generation) against the LLVM path, Rust and Clang.
- Keep fling distances consistent across frame rates, wake on photo completion instead of polling, and invalidate cached text when the system font scale changes. Measure [idle presentations and host GPU counters](ports/android/bench/README.md#idle-and-active-rendering) separately.

## Android SDK 0.2.0-rc.6

- Browse 30,000 simulated frames in [Lighttable](examples/lighttable/), open a preview, pinch to zoom and edit a bilingual note. The example uses two cancellable background jobs.
- Native scenes can expose controls to Android accessibility services. Enable `accessibility = true` in `rattle.toml` and provide meaningful labels and image descriptions.
- Use variable-height virtual lists, disclosure controls, hold-to-drag gestures and UTF-8 editor selections. Single-line start and end alignment follow paragraph direction.
- Backdrop blur uses local scratch textures. Eligible GLES frames redraw only the damaged band when EGL reports a usable buffer age.
- The ARM64 emitter combines adjacent stack accesses. The incremental linker reads unchanged functions in order without building a full lookup table.

## Android SDK 0.2.0-rc.5

This is the first public Android SDK candidate under the Rattle Core name. The standalone server remains `rattle-lsp` v0.1.0. [Install the kit](docs/installation.md#install-the-android-sdk) or [run Atlas](examples/atlas/).

- Browse [Dispatch](examples/depot.rt) as an adaptive grid, swipe between shipments and edit quantities with a numeric keyboard. Tab, Shift+Tab and directional keys also work without touch.
- The Android build session reuses compiler-checked MIR batches and unchanged interface files. The [Atlas comparison](docs/platforms.md) can record sustained scrolling, presentation gaps and process CPU usage.

- Reuse the background while dragging a sheet over a still scene. The [Dispatch example](examples/depot.rt) combines this with virtualized rows and a navigation stack.
- Use `install-android.py --setup` to check the host and request Android packages before activating the new SDK.
- Reuse checked direct model objects during undo and redo. Hot Reload sends a compressed delta when smaller and validates the reconstructed library before loading it.

- Build standard ARM64 APKs without downloading the NDK. Linux and Windows use the same `install-android.py`; `rattle doctor --full` checks the optional native toolchain.
- Compose [glass panels, gradient outlines, shadows and custom type](docs/platforms.md#designing-a-scene). Drag the Pulse header to open History with a shared landscape transition.
- Reuse SDK tables across model edits and avoid redundant aggregate copies and stack frames in the direct ARM64 backend.

- Build Android apps on Windows x64 without WSL using the [experimental Windows kit](docs/installation.md#windows-x64-android-kit). The compiler and language server are native PE executables. Use trusted inputs only.
- Try `rattle new trail --template pulse` for [vector paths, masks, blur, wrapped type, spring motion and page transitions](docs/platforms.md#designing-a-scene).
- Reuse checked application bodies on exact snapshot matches, including module paths and dependencies. A failed build does not replace the last good APK.

- Prepare the [Android SDK release candidate](docs/installation.md#move-the-android-sdk-to-another-machine) with an offline installer, `rattle doctor`, `check` and `lsp`. Ship the combined ARM64 frontend, checked UI library and optional callback DEX instead of a second bootstrap compiler.
- Design [responsive scenes](docs/platforms.md#designing-a-scene) with custom type, anchored elements and layered canvases. Try `rattle new poster --template studio`.
- Group background tasks and cancel computation cooperatively. Reuse resident textures and batch compatible draws. Compare [sustained input](docs/platforms.md#sustained-input) with Kotlin Compose.

- Page large trip journals in [Atlas](docs/platforms.md#atlas-a-multi-file-trip-planner), update forecasts concurrently and use [opt-in Android system requests](docs/platforms.md#android-system-requests). The first paged open migrates local SQLite storage to schema 3; older versions cannot read it.
- Ship checked UI library inputs with the Android SDK and reuse immutable hot reload modules on translated ARM64 emulators. Rebuild the ARM64 tools before packaging.

- Try [Atlas](docs/platforms.md#atlas-a-multi-file-trip-planner), an offline-first trip planner with a SQLite journal, multiline notes, reactive controls and optional weather updates. Native apps can opt into [SQLite](docs/platforms.md#sqlite-records) and [HTTP jobs](docs/platforms.md#background-jobs) separately.
- Ship both ARM64 debug renderers in the portable SDK. Rebuild the [optional LLVM translator](docs/platforms.md#optional-android-llvm-experiment) before using `--watch` or `--hot`.
- Reuse eligible ARM64 debug link layouts, cache Vulkan resources and stream hot updates over a foreground ADB session. Rebuild the cross tools with `./ports/arm64/setup.sh`.
- Reduce ARM64 aggregate copies, Vulkan draw and staging costs, redundant slider frames and background task memory.

- Split an [Android app into modules](docs/installation.md#rebuilding-an-app). Builds, watch mode and hot reload resolve nested files with Rattle's own module loader. Missing or conflicting modules leave the previous APK intact.
- Emit relocatable ARM64 ELF objects directly, reuse function code and relocations between edits, and improve register allocation across branches and loops. Rebuild with `./ports/arm64/setup.sh`.
- Reduce input latency for native button releases, avoid redundant worker frames and [measure Reset latency](docs/platforms.md#compare-android-runtimes). The portable Android SDK now includes a precompiled debug signing helper, without keys.
- [Reload a running Android model](docs/installation.md#hot-reload-on-android) with `rattle run android --hot`. Compatible edits preserve serialized state without reinstalling the APK. Rebuild the cross tools with `./ports/arm64/setup.sh` before using the resident compiler.
- Reuse ARM64 function code across edits, reduce array and record copy instructions, and reuse unchanged LLVM debug modules. Rebuild the [optional LLVM translator](docs/platforms.md#optional-android-llvm-experiment) for smaller compilation units.
- Reduce memory use for large lists, reuse native scrolling batches and [compare a multi-screen catalog](docs/platforms.md#compare-android-runtimes) against Java Views, Kotlin Views and Compose.

- Rebuild on save with [`rattle build apk --watch`](docs/installation.md#rebuilding-an-app) or install and restart with `rattle run android --watch`. Debug builds compile the model separately from the native renderer. [Compare signed APK rebuilds](docs/platforms.md#compare-android-build-times) against the Gradle examples.
- Add [adaptive grids, measured panels, animated scenes and multitouch](docs/platforms.md#responsive-scenes-motion-and-touch) to NativeActivity apps. Try selecting a preset, reversing a boarding-pass animation and dragging or resizing the sun.
- [Move the Android SDK](docs/installation.md#move-the-android-sdk-to-another-machine) between Linux x86-64 hosts, analyze `rattle new` projects with the bundled language server and reuse unchanged native objects across builds. `--no-cache` forces clean code generation.

- Create and run a Rattle Android project with `rattle new my-app`, `cd my-app` and `rattle run android`. See [native screen updates](docs/platforms.md#native-screen-updates) for the starter, flexible layouts, targeted redraws, animated meters, retained groups and settings. NativeActivity supports [background jobs](docs/platforms.md#background-jobs) and inline system text input.
- The experimental ARM64 backend uses NEON for byte operations and emits shorter code for fixed-size copies and branches. Rebuild it with `./ports/arm64/setup.sh`.

- Build [Fieldbook](docs/platforms.md#fieldbook-native-images-and-editing) with `--native --images examples/fieldbook-images` for offline images, note editing and search. Native scenes now reuse GPU batches during scrolling, support interactive back gestures and keep compatible Vulkan resources across window changes.

- Try the [Vulkan renderer](docs/platforms.md#experimental-vulkan-renderer) with `--native --vulkan`. GLES remains the default. NativeActivity requests unbuffered pointer delivery on Android 11 and later.
- Exercise retained cards and transitions with Air freight, and [measure device energy](docs/platforms.md#measure-device-energy) on phones with power rails.

- Build [x86-64 Android APKs](docs/platforms.md#optional-android-llvm-experiment) with `--abi x86_64 --llvm` on either Android host. Rebuild the translator with the updated patch. The benchmark now reports the installed Rattle ABI and rejects mixed architectures.

- Try [native Unicode shaping](docs/platforms.md#optional-native-text) on Android API 29+ with `--native --native-text`. The default APK still uses system layout. LLVM probes now compare model output against the direct ARM64 build. The Level benchmark can reject emulators and translated runtimes with `--require-arm64`.

- Compare NativeActivity builds with an [optional LLVM backend](docs/platforms.md#optional-android-llvm-experiment). The direct emitter now uses paired ARM64 vector transfers for large fixed copies and tracks register lifetimes across call-free branches. Numeric labels reuse glyphs, and the native renderer can reuse an EGL context on resume.

- Build scene-only Android apps with [`--native`](docs/platforms.md#nativeactivity-without-application-dex) to use NativeActivity without application DEX. The default host remains available for widgets and accessibility. Rebuild the ARM64 tools with `./ports/arm64/setup.sh`.

- Load Android scene rendering separately from the model and release temporary blur targets after transitions. Short unindexed queries now scan a single stream of UTF-8 bytes. The ARM64 emitter can combine byte comparisons with mask extraction and fold unsigned branches where the input range is known.

- Run scene rendering on a dedicated thread with Rattle-managed EGL, native frame callbacks and batched geometry. Add windowed text lists, optional background scene work and a UTF-8 pair index. The ARM64 emitter now uses NEON for byte comparisons and mask packing. Rebuild with `./ports/arm64/setup.sh`.

- Support mixed floating-point and integer Android imports with up to 16 arguments. Use ARM64 vector copies when initializing arrays of large elements.
- Pack scene instances into 40 bytes and grow the text atlas on demand. The optional Android benchmarks now include Java Views and a searchable parcel catalog.

- Add direct ARM64 scalar C imports to the Android build and move instanced GLES submission to Rattle. Run `./ports/arm64/setup.sh` to rebuild the cross-linker before building apps.
- Replace `Reply::TILE` and `changed_tile()` with `Reply::PATCH` and `changed_control()` for keyed scene updates, including sliders and sheets. Scenes can request 90 or 120 Hz on supported displays. Add an optional [Android comparison](docs/platforms.md#compare-android-runtimes).

- Add themed Rattle UI components, batched state updates, a navigation stack, pinned navigation, sliders and modal surfaces. [Pocket](docs/platforms.md#scene-components-and-state) demonstrates local storage, deposit tracking and undo.
- Add a Rattle layout tree and a single-surface OpenGL ES 3.0 renderer with gradient materials, text caching, accessible actions and animated transitions. `examples/rounds.rt` shows a 96-stop inspection route and a filtered review screen.
- Batch disk snapshots with UI events and move disk-backed startup off the UI thread. The ARM64 port can keep more locals in registers and uses 16-byte SIMD copies.

- Android applications can own `Vec` and `String`, navigate between screens, refresh just the body, and save private data asynchronously. Today adds projects, live search, task editing and due dates.
- The APK builder runs Rattle's MIR optimizer by default. Use `--no-optimize` for comparison. Rebuild the experimental cross-linker with `./ports/arm64/setup.sh` before building APKs.
- [Build Android test APKs](docs/platforms.md#android-apps-experimental) for the warehouse, checklist and counter. Rattle UI supports typed models and messages, reusable components, keyed native controls and versioned instance state on the shared `arm64-v8a` host.
- [Cross-build ARM64 programs and a Linux server package](docs/platforms.md#experimental-arm64-builds) from an x86-64 checkout. This experimental path is separate from the release and does not support formal verification.
- The checkout now contains the pinned Rattle, AnTT and x86 model sources in `language/`. Run server development commands from `lsp/`. The installed `rattle-lsp` command and protocols are unchanged.
- [Build the SDK locally](docs/installation.md#build-the-sdk-locally) from the bundled standard library and trusted Rattle and AnTT executables.
- [Package a local SDK](docs/installation.md#rebuild-the-release) and [install proof inputs from Bazel](docs/installation.md#build-proof-inputs-locally) without downloading prebuilt archives. Both paths enforce the release input digests.
- [Run the warehouse desktop example](docs/warehouse.md#run-the-interactive-example) with RPUI and SDL3, or run its rendering and input tests without a display. The desktop and proof examples share one Rattle inventory library.

## 0.1.0

First public release, targeting [Rattle 3237c14](https://github.com/anthropics/rattle/commit/3237c1496bb7566637d2bacf51c67d8c984d4e56) on x86-64 Linux with AVX2.

- A relocatable Linux package and SHA-256-checking installer. The compiler executable and proof cache are optional downloads.
- LSP over stdio with project diagnostics, completion, hover, signature help, navigation, references and rename.
- A shared semantic index for CLI/JSON and local MCP. Nine operations cover discovery, context, diagnostics, impact, preview, proof inspection, verification and structural edit plans.
- Snapshot and source checks for proposed edits. Applying the plan remains the client's responsibility.
- Optional upstream Rattle and AnTT verification, including a [warehouse example](docs/warehouse.md) that distinguishes type checking from meeting a contract.

Project discovery supports plain roots and a static subset of Bazel declarations. Verification has a narrower scope than source analysis. See [compatibility](docs/installation.md) and [trust boundaries](SECURITY.md).
