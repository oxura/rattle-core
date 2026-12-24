# Platforms and remote use

The standalone **rattle-lsp v0.2.0** release runs on **x86-64 Linux with AVX2**. Use an x86-64-v3 CPU, a kernel with working user namespaces, `memfd_create` and `pidfd_open`, and [bubblewrap](installation.md). The installer checks architecture and AVX2, creates a sandbox and type-checks a small program. For the separate [Android SDK](installation.md#create-an-android-app), choose a Linux or Windows build host below.

| Client machine | Where the server can run |
| --- | --- |
| Linux x86-64 | Locally with the required CPU and sandbox support. |
| Windows x64 | The [Android candidate](#windows-android-host) includes native compiler and LSP executables. Use [WSL 2](https://learn.microsoft.com/en-us/windows/wsl/compare-versions) or SSH for the standalone Linux release, source builds and proof tools. Keep the upstream checkout on a Linux filesystem. |
| macOS Intel | An x86-64 Linux VM exposing AVX2, or an SSH host. No Mach-O executable. |
| macOS Apple Silicon | An x86-64 Linux SSH host. [Intel translation in ARM Linux VMs](https://developer.apple.com/documentation/Virtualization/running-intel-binaries-in-linux-vms) is not a native port; the Linux guest, CPU flags and sandbox are separate requirements. |
| Linux ARM64 | For the release, use an x86-64 Linux SSH host. An [experimental cross-build](#experimental-arm64-builds) is available from source. |

The tested execution environments are Linux x86-64 on hardware and a Linux x86-64 KVM guest. WSL, macOS hosts, translation and ARM hardware have not been validated. A successful remote request demonstrates the transport, not native support on the client.

## Use the same protocol over SSH

Install on a trusted Linux host. Keep the project there and configure an SSH alias `rattle-host` with host key verification and noninteractive authentication. From any OpenSSH client:

```sh
ssh -T rattle-host .local/bin/rattle-lsp diagnostics --workspace warehouse
ssh -T rattle-host .local/bin/rattle-lsp mcp --workspace warehouse
```

Here `warehouse` is relative to the remote user's home. For a client that launches an MCP process:

```json
{
  "mcpServers": {
    "rattle": {
      "command": "ssh",
      "args": ["-T", "-o", "BatchMode=yes", "rattle-host", ".local/bin/rattle-lsp", "mcp", "--workspace", "warehouse"]
    }
  }
}
```

Keep remote shell startup silent on stdout. Use fixed command arguments; SSH joins the remote command for a shell. For arbitrary JSON use `--params -` and send the payload on stdin, not in the remote command. `-T` prevents terminal line editing. The connection carries project information, so use a host you trust. This does not sync files or apply edits.

For LSP, run the editor's language client on the same remote filesystem as the server or use an editor that maps file URIs. A plain SSH pipe will not translate Windows paths, move local changes to the remote disk, or make a local checkout and a remote snapshot interchangeable.

For WSL 2, install **inside** the Linux distribution. A Windows client can invoke `wsl.exe --distribution Ubuntu --cd ~ --exec .local/bin/rattle-lsp mcp --workspace warehouse` if the distribution is named `Ubuntu`. First run the diagnostics example inside that distribution. No Windows installer or service is required.

## Why cross-compiling the launcher isn't enough

The server is Rattle code linked with the compiler. Upstream [supports one target](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#limitations). Its [linker](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/link/src/elf.rt) writes x86-64 ELF relocations. ABI tables, SDK layouts, OS interfaces and the [x86/Linux model](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model) are target-specific. Verification also uses prechecked Linux logic and an exact compiler identity. A verdict concerns that model, not the client OS.

The Python launcher uses Linux namespace mounts and memory-backed descriptors; the proof host uses a local socket and process descriptors. Packaging those scripts alone wouldn't move the compiler or establish equivalent isolation on another OS.

### Windows Android host

The Windows kit is an experimental **build host**, not a target for Windows GUI applications. [Install the ZIP](installation.md#windows-x64-android-kit) for `new`, `check`, `lsp`, `doctor`, `build apk` and `run android`. The install requires no WSL or Linux runtime. Android targets remain ARM64. Debug, release, watch and hot reload use the same app and UI sources as Linux. A Windows ADB stream can stop at byte `0x1a`; the hot channel encodes blocks in Base64 and decodes them on Android before the loader checks ownership, size and state compatibility. Linux keeps its direct binary stream.

The [emitter](../ports/windows/emit.rt) feeds the compiler's checked MIR to its x86-64 backend. A [build-only overlay](../ports/windows/runtime.patch) redirects runtime calls and writes a section plan instead of a Linux executable. [GNU ld](../ports/windows/link.py) places those sections in PE32+ images and checks the relative addresses. A [Win64 gate](../ports/windows/gate.S) switches between the Rattle stack and the native thread stack. The [host](../ports/windows/host.c) provides the file, memory, timing and synchronization operations used by these tools. This is not a general port of every library OS operation. It does not provide a Windows bootstrap compiler, a sandbox or a Windows proof model.

Local validation uses Windows Python, OpenJDK and Google's Windows SDK/NDK under Wine, not a physical Windows workstation. The [CI workflow](../.github/workflows/ci.yml) includes a separate Windows test. An Android x86-64 emulator advertising ARM64 runs that APK through a native bridge. Neither Wine nor a translated APK establishes native hardware performance.

## Experimental ARM64 builds

Start on a trusted [x86-64 Linux source checkout](installation.md#build-from-source) with the project SDK, Git, `flock` and GNU `patch`. These are local experiments, not release artifacts. No ARM hardware or macOS host has been validated.

```sh
./lsp/setup.sh                       # skip if the SDK is already installed
./ports/arm64/setup.sh               # cross-linker and Linux ARM64 host tools
./ports/arm64/build.py --target //ports/arm64:stock
./ports/arm64/build.py --hosted --target //ports/arm64:stock
./ports/arm64/test.py --samples     # requires qemu-aarch64-static
./lsp/tools/package.sh --arm64       # builds the server and an isolated Linux archive
```

Use `--arm64 --local` with a locally built SDK and generated notices. The package goes to `build/arm64/package/`, not `dist/`. Copy the archive and `SHA256SUMS` to an empty directory, run `sha256sum -c SHA256SUMS`, extract the archive and run its `rattle-lsp` with Python 3.11+, bubblewrap and a Linux kernel with the same sandbox features as the x86-64 release. On x86-64, launching that package requires a registered AArch64 `binfmt_misc` interpreter that works inside the sandbox. The tests of generated programs invoke QEMU explicitly.

Run `./ports/arm64/test.py --package /path/to/extracted/rattle-lsp` to check the launcher, LSP, warehouse walkthrough and proof isolation. The package supports editing and analysis, including CLI/JSON and MCP. It has no proof installer. Proof execution returns `unavailable` even when a host proof cache is present. Check-only edit plans can still use the local hashing service. An x86-64 MIR verdict is **not** evidence for emitted ARM instructions.

### Running the compiler on ARM64

By default `build.py` runs the x86-64 SDK and cross-linker. `--hosted` runs `build/arm64/host/rattle-front` and `build/arm64/host/arm64-link`, both AArch64 executables. On x86-64 the driver explicitly runs them under `qemu-aarch64-static`. The host experiment needs the prebuilt SDK libraries, but not its compiler executable. The two builds should give byte-identical `.rti`, `.rtc`, `.rtb` and ELF files for the stock example.

The [frontend adapter](../ports/arm64/src/frontend.rt) uses upstream's argument parser, session, layout checks and serializers for `interface` and complete `bodies` only. The upstream bootstrap command lacks `bodies`; the full CLI links the AnTT Rust facade. This is not a self-hosting bootstrap, optimizing compiler, prover or drop-in replacement for `rattle`. The compiler tools are separate from the server package.

### Scope and provenance

- The [build driver](../ports/arm64/build.py) accepts explicit static targets from the server's project model, relative to `--workspace` (default: current directory), or `--server` for this checkout. It generates complete `.rtb` bodies with the existing compiler. The [linker](../ports/arm64/src/main.rt) checks compiler identity, limits, body availability, crate versions and item IDs before emission. It does not verify programs. Only use trusted compiler inputs.
- [xymoxy's Rattle emitter](https://github.com/xymoxy/rattle/tree/f303a4ba99bf85ee89e3bea5788657ffcc01db6b/rattle/compiler/backend/arm64) and runtime tests are pinned by commit and archive digest. A [local patch](../ports/arm64/vtable.patch) keeps methods needing more type arguments out of dynamic dispatch slots and rejects unsupported dynamic generic calls. The main compiler, SDK and proof pins are unchanged. The cached archive is under `build/arm64/`; an unexpected repack fails closed.
- Linux produces a static AArch64 ELF, tested under QEMU's Cortex-A53 model. The frontend still uses upstream's x86-64 Linux layout and target constants. The runtime translates a subset of OS calls and structures. Foreign calls, including the SDL bridge, are not supported. The [headless warehouse renderer](warehouse.md#run-the-interactive-example) can be cross-built after `./examples/warehouse-ui/build.sh --test` using `./ports/arm64/build.py --target //examples/warehouse-ui:check`.
- `./ports/arm64/build.py --server --platform arm64-macos` emits a Mach-O executable under `build/arm64/arm64-macos/`. This tests encoding only, not execution, code signing acceptance or a macOS sandbox. Neither format is an Android shared library.
- Optional comparison: build [roscopeco's translator](https://github.com/roscopeco/rattle/tree/5a4ea32c0131410eeeecd852e735c43165920990/port-macos/rattle-arm64) with `cargo build --frozen` in that directory, then pass `--llvm /absolute/path/to/target/debug/rattle-arm64` to `test.py` with Clang and `ld.lld` installed. Both generators consume the same inventory and test bodies. The LLVM test compiles a Darwin object, then retargets the freestanding calculation to Linux with only an exit instruction sequence. It does not run the Darwin runtime or supply a general Linux LLVM backend.

## Android apps (experimental)

Application code lives in Rattle, including the screen, messages and state transitions. The [counter](../examples/counter.rt), [task manager](../examples/tasks.rt), [gate inspections](../examples/rounds.rt) and [warehouse](../examples/warehouse-android/src/lib.rt) share the same [UI library](../sdk/ui/src/lib.rt) and Android host. Java handles lifecycle, native widgets, accessibility, keyboard and file I/O. An event and its optional disk snapshot share one JNI call when they fit in the same buffer. Larger snapshots use a separate request.

On the [ARM64 build host](#experimental-arm64-builds), install JDK 17 or newer with `javac` and `keytool`. Set `ANDROID_HOME` (default `$HOME/Android/Sdk`) with SDK platform 36, Build Tools 36.0.0 and NDK 28.2.13676358. Run `./ports/arm64/setup.sh` after updating the emitter. No Gradle project or Android Studio is required.

```sh
./ports/android/apk.py examples/counter.rt
./ports/android/apk.py examples/tasks.rt
./ports/android/apk.py examples/warehouse-android
adb install -r build/android/tasks.apk
```

These local test packages target Android API 26 or later. The default ABI is `arm64-v8a`. To run without ARM translation on an x86-64 emulator, use [the optional LLVM backend](#optional-android-llvm-experiment) with `--abi x86_64`. Each APK contains one ABI.

The package ID is `org.oxura.rattle.<name>` using the directory basename without `-android`. Use distinct names. The builder signs with a local, disposable `build/android/debug.p12` key and checks the APK signature and 16 KiB alignment. Do not distribute this key or use it to sign releases. A different key requires uninstalling the previous test package first, which removes its data.

To write another app, copy `examples/counter.rt` to `demo.rt` and run `./ports/android/apk.py demo.rt`. Single files get `core`, `std` and `ui` automatically. For more dependencies use an `app` library in the checkout as in the [warehouse project](../examples/warehouse-android/BUILD.bazel). The low-level `apk.py` builder caches only the shared Android runtime DEX. For [incremental native builds](installation.md#rebuilding-an-app), use `rattle build apk` in a project created with `rattle new`.

The direct Android backend writes relocatable AArch64 ELF objects from machine words. Watch mode retains SDK function tables, reuses unchanged bodies and rebinds references to the current program. The standalone `aarch64-scalar` target remains available for assembly inspection.

In the [installed kit](installation.md#move-the-android-sdk-to-another-machine), Build Tools 36.0.0 links the model and activity entry into `librattle.so`. Its `DT_NEEDED` entry selects the adjacent `librattle_host.so`. The kit ships separate hosts for GLES and Vulkan, each with and without the debug reload loader. An update replaces only the model, not the renderer. Apps with optional capabilities and builds from source still use NDK Clang and LLD. An incompatible kit is an error, not a request to install an arbitrary linker.

For optimized builds the APK builder runs the original compiler's MIR optimizer and checks its rewrites against the input bodies. This does not use the x86-only optimizing machine-code backend. Compare with `./ports/android/apk.py examples/tasks.rt --no-optimize` when investigating size or code generation; both commands replace the same output APK. Rebuild the cross-linker with `./ports/arm64/setup.sh` if coming from an older checkout.

In a portable SDK Release build, optimization spans the app, UI library and model adapter. The prebuilt platform host remains a separate library. Debug and hot updates keep the model boundary and favor edit latency. The direct emitter can vectorize unit-stride unsigned reductions, counts and some single-buffer updates with NEON. It processes eligible updates in 64-byte groups and leaves partial vectors to the scalar loop. Exact multiples can skip the scalar body when all intermediate values are local to the loop. Unsupported control flow, strides and multi-buffer updates stay scalar. See [the differential checks](../ports/android/bench/README.md#arm64-code-generation) for scope and reproduction.

### Tempo: declarative UI

Use the [Tempo example](https://github.com/oxura/rattle-core/releases/download/android-v0.2.0-rc.8/tempo-example-0.2.0-rc.8.zip) with the matching installed SDK, or [build the toolchain](installation.md#build-from-source) and use `../../rattle` instead of `rattle`. From the extracted root or repository root:

```sh
cd examples/tempo
rattle check
rattle build apk
rattle run android
```

Select Tuesday on the chart and log five minutes. Adjust the day from the menu, inspect the distribution under Mix and edit a note. Under Plan, select a date and tap the time sheet to expand it. Daily minutes, note and planned start are private to this installation. This is a local week with sample data, not a tracker or alarm service.

```rust
use ui::view::{Label, View};
use ui::motion::Animation;

let title = Label::new("Log 5 minutes", t.on_accent).size(17).bold();
ui.component(&View::new(6, title.build()).background(t.accent).radius(24)
    .padding(16).transition(Animation::spring(520, 45)).on_press(Action::Log));
```

- [View](../sdk/ui/src/view.rt) borrows row and column cells. It measures at the current font scale unless given an explicit height. One row binds one action. Prefer short, meaningful labels. Keep keys unique across the page. `transition` and `ui.reflow` animate keyed full-width positions and sizes **including hit targets**. Reorder with a full render, not a patch. Use ordinary motion for paint-only transforms.
- [Materials](../sdk/ui/src/scene.rt): `Panel::mesh` interpolates a two-by-two grid of premultiplied ARGB colors. Combine `continuous`, `inner_shadow`, outlines and a live `Panel::glass` backdrop in a stack. Blur captures earlier layers and costs more than a tint. `ui.contour` traces a single stroked contour or interpolates matching Move/Line/Quad/Cubic/Close sequences; check `ui::plot::compatible` first. Progress is 0..10000. Geometry changes require new alpha masks, not just new colors.
- [Plots](../sdk/ui/src/plot.rt): `series` takes 2–128 samples and an optional area fill. `ring` takes 2–32 positive weights and colors. Both emit zero-based `Slide` events. Pass an audible label with the selected value and units. Use arrow keys as an alternative to dragging.
- [Controls](../sdk/ui/src/widgets.rt): use `calendar` with a valid Gregorian YYYYMMDD and 52 reserved keys; `time_picker` uses minutes since midnight. `sheet_stops` accepts increasing visible heights in dp; full expansion is implicit. A tap expands the preview. Back requires a Cancel action. End a scrolling page with `floating_navigation` or a virtual tail, not both. `variable_grid` uses changes by **visual row**, while `list_item` receives a flat index. Recompute boundaries with `grid_columns` on rotation.
- Set `rich_text = true` for the native editing toolbar. Select text and toggle bold (`**`), italic (`_`) or strike (`~~`). The preview shows styled text; the original UTF-8 string retains the markers for further edits. This is inline markup, not a Markdown parser. Without the bridge the editor still accepts plain source. Android owns the draft, selection, composing text and undo; only Save emits `Submit`. On API 30+ the bridge follows the system IME animation when motion is enabled.
- For opt-in selection feedback, set `haptics = true`, return `reply.device(id)` and write `ui::device::haptic(out)` in `request`. Consume `device::response` in `completed`. The shared device lane replaces an outstanding request; do not interrupt a picker. System settings or hardware can prevent feedback. No vibration permission is requested.

### Native scenes and accessibility

With the [Android SDK](installation.md#install-the-android-sdk) installed, extract the [Lighttable example](https://github.com/oxura/rattle-core/releases/download/android-v0.2.0-rc.8/lighttable-example-0.2.0-rc.8.zip) or use a checkout. From the root, with an authorized ARM64 test device connected:

```sh
cd examples/lighttable
rattle doctor --install-android
rattle run android --images ../fieldbook-images
```

Lighttable is a contact sheet, not a benchmark of 30,000 unique decodes. Six local images repeat across 30,000 virtual frames. **Check exposures** starts two workers that count clipped frames from deterministic, simulated meter readings. Scrolling and opening a photo remain available; leaving the list cancels outstanding work. Pinch a preview, change **Zoom** or tap to reset. **Collection notes** opens a bilingual field with the first line selected.

Set `accessibility = true` in `rattle.toml` to include the Android bridge (DEX; requires the NDK when building a custom host). When an accessibility service is enabled, the foreground page supplies virtual nodes for visible rows. Labels, alternative text, checked state, selected tabs and slider ranges come from the scene. A service can focus, click, scroll, expand a section, or adjust a slider. A displayed sheet hides the page behind it. A stale snapshot cannot send a click to a replacement page. An editor uses Android's own text controls. Provide labels and non-gesture alternatives: a decorative vector or a gesture itself does not describe an action.

- `ui.variable_list(count, first_height, &[(index, height), ...])` uses the same item callbacks and restrictions as `virtual_list`. Each boundary changes the height in dp from that index onward. Use strictly increasing, nonzero indices below `count` and heights of at least 48 dp. Only height changes and a window of rows are retained.
- `ui.disclosure(key, message, theme, label, expanded)` emits a header. Draw its contents when expanded and return `Reply::RENDER` on toggle. `Gestures::HoldDrag` leaves movement before 350 ms to the page. `Gesture.x/y` are viewport coordinates in dp. For a pinch, transform a point with `x * scale + translate_x` and `y * scale + translate_y`.
- `ui.scene_selection(key, message, title, &value, start..end, multiline, height, &face)` takes ordered UTF-8 byte boundaries, not character indices. An empty range positions the caret. An ordinary text field uses the tap and Android text layout. Single-line start/end alignment follows paragraph direction; this does not mirror the whole scene.
- GLES can scissor a single window batch to the union of changed bands since that back buffer was last used (ages 1–4). Unknown history, transitions, multi-batch scenes and Vulkan use full draws. Both renderers downsample the backdrop's padded footprint by two, or four for blur radii of at least 40 physical pixels.

### NativeActivity without application DEX

For a scene-only application, build the same Rattle source with `--native` after running `./ports/arm64/setup.sh`. The resulting package can coexist with the default app. It has its own data directory; installing one does not migrate the other's data.

```sh
./ports/android/apk.py --native examples/pocket.rt
adb install -r build/android/pocket-native.apk
adb shell am start -n org.oxura.rattle.scene.pocket/android.app.NativeActivity
```

The [native host](../ports/android/src/native.rt) uses Android's `NativeActivity` and the NDK's `android_native_app_glue`. One looper owns the model, input, window and frame callbacks. It applies keyed changes, scrolls windowed lists and packs the same geometry for both renderers. On API 30+ the focused window requests unbuffered pointer delivery; the looper still coalesces bursts. Earlier releases keep Android's input batching. Tap or drag a slider, press Back to dismiss a sheet, or drag its handle down. Tab and the arrow keys move focus; Home, End and Page Up/Down scroll.

The APK contains one native library and no application Java classes. This does **not** remove the Android framework or ART. The [renderer](../ports/android/src/display.rt) assembles short ASCII numbers, percentages and numbered labels from cached glyphs and prefix runs. By default a [JNI adapter](../ports/android/masks.c) obtains glyph coverage, fractional advances and vector drawables from Android. Shaders ship as assets.

The default GLES renderer starts loading the driver while Android prepares the window. On a surface change it releases the window and its buffers but can keep an idle EGL context, shaders and atlas for the next surface. This trades some background memory for faster resume. A low-memory callback while detached, a lost context or a changed atlas width discards the cache.

When a surface opens, the native looper handles queued Android window and inset changes before submitting the first frame. It does not wait for the next vsync. A slider consumes each new position once, including a final position delivered only at release. A removed slider or replaced page drops the capture.

The native host schedules one-shot Choreographer callbacks. On Android 13 and newer it samples motion at the preferred presentation time; older devices use the frame timestamp. A photo still decoding does not request continuous frames. The worker wakes the looper on completion. Single-line text can reuse a measured mask when it fits another width. Ellipsized and wrapped layouts keep their width constraint, and density or font-scale changes invalidate the masks. See [idle measurements](../ports/android/bench/README.md#idle-and-active-rendering).

This mode is experimental. Set `Application::scene_only()` to true and emit only scenes. A widget app launched this way quits with a `Rattle` logcat error. Use the default host for a screen reader's virtual view hierarchy, inline editable fields, mixed screens or background scene work. Model updates and durable saves run on the native looper; blocking work delays input. `--probe` tests a separate static build of the same model, not the window or renderer.

For an unpressed page without a bottom bar or bitmap images, a single batch of up to 512 records can stay on the GPU. The renderer scrolls the batch with a vertex offset and rebuilds it when the viewport leaves the prefetched range. A changed page, list window, mask atlas or viewport invalidates the batch. Larger pages still stream in batches. Drag right on a detail page to navigate back; short drags spring back. Animated pages, sheet settling and fling motion respect the system's animation setting.

### Dispatch: interactive virtual lists and sheets

Run `rattle new depot --template depot`. [Dispatch](../examples/depot.rt) derives 50,000 freight labels from their indices and stores at most 64 changed assignments. It has no database or network dependency.

- On a native page, end the frame with `ui.virtual_list(count, height_dp)`. Choose a fixed height of at least 48 dp, increasing it with `ui.scaled` for large text. `Application::list_item(index, theme, draw)` calls `draw` once with a static element tree. The host retains the visible rows and four extra rows on each side; overlapping rows survive scrolls. It does not generate the off-screen tail. An item is one action; use `select_item(index)` and return `Reply::RENDER` after changing the ordering. Don't put editors, animated meters, a bottom bar, other layers or a modal on that list page. The latest list position is restored on return to the same page ID.
- For a responsive grid, use `ui.virtual_grid(count, min_width_dp, height_dp)` instead. The host chooses one to eight equal columns, keeping the same width on the last row. Both dimensions must be at least 48 dp. Item indices run left to right and then down. Font scaling can reduce the number of columns. Rows without photos or live glass can reuse packed geometry and text while scrolling.
- To swipe between detail pages, call `ui.carousel(previous_key, next_key)` directly after the page header and any transition policy. Pass the keys of visible press actions, or zero at an endpoint. Assign a distinct page ID to each destination. Swiping and Left/Right invoke the same actions as tapping. Back still returns to the parent. Use Tab and Shift+Tab to traverse controls, arrows to navigate cells and Enter to activate. `number_field` requests a numeric IME without filtering pasted drafts; validate with `Field::number`.
- Open a shipment, then **Routing details**. `Navigator::pop_to` returns to a named ancestor, `replace` changes a step in place, and `navigate` accepts an entire bounded path. Validate application-specific IDs before restoring a path.
- **Edit assignment** opens `ui.bottom_sheet(id, theme, peek_dp)`. Tap the preview or drag up. Drag the handle down to collapse, pull further to dismiss, or choose Cancel. While a sheet covers a stable photo or glass background, the renderer can keep a full-resolution color texture and draw only the overlay above it. This is not partial display scanout. Pending images, animations, a new page revision, resize or surface loss prevent reuse.
- `Field<N>` holds a UTF-8 draft with an inline error. `required` rejects blank values; `number` accepts bounded ASCII decimal input without overflow. Use `form_field` with distinct keys and messages. Validate the entire draft before committing. Closing the sheet in Dispatch discards the draft without changing a saved shipment.

### Atlas: a multi-file trip planner

For a standalone copy, see the [Atlas source and walkthrough](../examples/atlas/). The archive includes all six illustrations.

[Atlas](../examples/atlas/main.rt) uses the Android project CLI, the [Fieldbook illustrations](../examples/fieldbook-images), a [local indexed journal](../examples/atlas/journal.rt) and [native scenes](../examples/atlas/views.rt). From a checkout with the Android tools installed:

```sh
cd examples/atlas
../../rattle run android --images ../fieldbook-images --vulkan --hot
```

Choose **Lake Bled → Plan a trip**, enter a name and a note, adjust the duration and choose **Save trip**. Return to **Places** and search for a word from the note. **My trips** lists the newest trips first. Open one to edit or delete it. A saved trip survives a cold start; navigation and draft fields survive compatible hot updates but are not committed to the journal.

Atlas reads eight trips at a time from private SQLite storage. Trip names and notes are limited to 64 and 144 UTF-8 bytes respectively. Search folds ASCII case. **Refresh weather** sends the selected destination's fixed coordinates to [Open-Meteo](https://open-meteo.com/). **Sync all forecasts** updates all six places, up to three requests at once. Neither action uses GPS or uploads the journal. Failed updates keep the last successful reading and UTC timestamp. See [Open-Meteo's terms](https://open-meteo.com/en/terms) before distributing an app. Omit `--vulkan` for GLES; omit `--hot` to install the regular debug app, which has its own storage.

Open **Trip tools** below a destination's trips to set its cover photo, launch a map, request your current location or post a local notification. Location is displayed only on this screen. Opening the map sends the destination coordinates to an external app. The camera and system picker require installed handlers. The host imports a private JPEG, not a persistent URI grant.

From the repository root, run `./ports/android/apk.py --native --images examples/fieldbook-images --probe ports/android/tests/atlas.c examples/atlas/main.rt` to exercise the model under QEMU. Add `--abi x86_64 --llvm "$translator"` for a bytewise comparison with the LLVM model.

### Fieldbook: native images and editing

[Fieldbook](../examples/fieldbook.rt) is an offline notebook. Build it for an ARM64 device:

```sh
./ports/android/apk.py --native --images examples/fieldbook-images \
  --probe ports/android/tests/fieldbook.c examples/fieldbook.rt
adb install -r build/android/fieldbook-native.apk
adb shell am start -n org.oxura.rattle.scene.fieldbook/android.app.NativeActivity
```

Search for `Japan`, open Mount Fuji, save a note and mark the place visited. Swipe back, clear the search and find the place by a word from the note. Search folds ASCII case and otherwise matches exact UTF-8 sequences. A cold launch keeps the visits and notes but not the query. Android instance restoration also preserves the page and query.

These two scene APIs require `--native` and work with GLES or Vulkan:

- `Element::Image("fuji.webp", 16, "Mount Fuji")` crops a packaged image to fill its cell, with a radius in dp. Pass a dedicated flat directory of PNG, JPEG or WebP files with `--images`. The build packages all files in it. Names are at most 96 ASCII characters: letters, digits, `_` or `-`, then `.png`, `.jpg`, `.jpeg` or `.webp`. Do not put private media here. No network or external storage access is needed.
- A worker decodes one static bitmap at a time. Each source is limited to 8 MiB and 16,384 pixels on either axis. Downsampling bounds each texture to 512 × 512. Twelve cache slots are shared by the visible pages and transition capture. Alternative text appears while loading, on failure or if all slots are in use. This is not a full-resolution photo viewer.
- `ui.scene_editor(key, message, title, &value, search, height, &face)` places a single-line Android `EditText` over the row. NativeActivity owns the drawing surface, so a transparent, nonmodal `Dialog` provides the row's window and the system selection toolbar. Android handles composition, cursor placement and clipboard. Only **Search** or **Save** commits `Event::Submit`. IME Done hides the keyboard; Cancel or dismiss discards the draft. The `ui::Text<N>` limit is 1–16,384 UTF-8 bytes; oversized submissions are rejected, not truncated. Drafts are not saved. An editor result from a superseded page is ignored.

### Native screen updates

[Reading log](../examples/reading.rt) is the `rattle new` starter. Its model, screen, preferences and logic are Rattle. The system provides the input method and platform APIs. To exercise the SDK without creating a project:

```sh
./ports/android/apk.py --native --probe ports/android/tests/reading.c examples/reading.rt
./ports/android/apk.py --native --probe ports/android/tests/dispatch.c ports/android/bench/dispatch.rt
```

- `Element::Flow(&flex)` lays out `Item(basis, grow, cross, element)` children. `Flex::row` and `Flex::column` take a gap in dp and up to 1,024 items. Zero cross size stretches within the line. Growth is weighted; excess basis shrinks proportionally. Enable `wrap` with explicit line sizes, set `align` across the line and `justify` for leftover space. This is a bounded, explicit-size layout, not CSS or intrinsic text measurement.
- On NativeActivity, `ui.layer(1)` through `ui.layer(8)` start independent groups of rows. Use each slot once per full page; `ui.layer(0)` returns to ordinary drawing. Don't mix groups with bars, virtual lists or modal contents. Groups containing photos or animated meters stream normally. A patch invalidates affected groups; changed heights, atlas eviction and viewport changes can invalidate more. Large batches may stream instead of being cached.
- One `Element::ProgressTo(percent, argb, duration_ms)` per native row animates fill and color on the frame clock. Keep the row key stable. Retargeting starts from the displayed value. Turning off system animations skips interpolation.
- To persist small settings, call `Preferences::save` and `Preferences::read` inside your versioned snapshot. `set` returns false on overflow. Limits: 128 entries, nonempty keys up to 128 bytes, values up to 16 KiB and a 32 KiB total entry budget including length words. This is private app state, not encrypted secret storage.

#### Responsive scenes, motion and touch

Build the [interval picker](../ports/android/bench/grid.rt), [boarding pass](../ports/android/bench/motion.rt) and [two-finger canvas](../ports/android/bench/gestures.rt) with `ports/android/apk.py --native ports/android/bench/grid.rt` (substitute the file name). For the project CLI use the example as `main.rt`.

- `ui.grid(min_width, gap, &tiles)` accepts `ui::controls::Tile { key, message, content }`. Use distinct keys. Width and system font size determine the column count; the tallest cell sets row height. The last row fills the available space. Return `Reply::RENDER` when a grid changes, not a single-cell patch. `ui.action_row` combines a title, secondary line and disclosure icon.
- `ui.measure(width, &element)` returns a preferred height in dp. `ui.measured_panel` uses it at screen width. Text reserves one scaled line box per element; this is not a glyph-width or paragraph-wrapping API. Use explicit spans for custom artwork. Images default to a square. Column children with a zero span share space equally.
- `ui.animated_panel(key, slot_height, target, millis, &element)` animates a passive subtree. `ui::motion::Motion` specifies position and dimensions in dp relative to the slot, centered scale in percent and per-paint opacity (0–255). The host transforms the drawing, not layout or touch targets. Changing the target mid-flight starts from the current pose. The first frame, zero duration and disabled animations snap to the target.
- Opt a `scene_action` into `Gestures::Horizontal`, `Vertical` or `PanZoom` in `Application::gestures`. In `gesture`, use `dx` and `dy` as **totals** from touch-down in dp, `scale` as a ratio, and `vx` and `vy` in dp/s. Preview on `Drag`, revert on `Cancel`, commit on `Release`. A single-finger release can report a `swipe`. Request optional `Glide` events with `Reply::PATCH.inertia()`; a new touch interrupts them. Provide a tap or keyboard alternative. These gesture and motion APIs target NativeActivity, not the widget host.

### Reactive rows and text input

For fixed scene layouts, group dependent rows in `ui.region(slot, |ui| { ... })`. Each `Signal::get(ui)` inside the closure subscribes that region to the signal. Use distinct signal slots and distinct region slots (0–31 in each namespace). Call the same region declarations in `view` and `redraw`, as in [Atlas](../examples/atlas/views.rt). Return `signal.set(value)` from the event handler: equal values skip rendering, otherwise only subscribed closures run and replace their dependencies. The changed control must be included. Use `value()` for an untracked read. Regions cannot nest; return `RENDER` for structural changes. This tracks explicit signals, not arbitrary field writes.

`scene_text_area` opens a scrollable Android EditText over the row. Enter inserts a newline. Android handles selection, composing text and undo. Only **Save** commits. An invalid surrogate or excess UTF-8 bytes leaves the draft open. The app supplies its own collapsed preview; an active native composition is not a durable snapshot.

### SQLite records

Set `sqlite = true` in `rattle.toml` for a persistent NativeActivity app. In `store`, write `out.records(last_id, count)` then one `out.record(id, bucket, |out| { ... })` per row, in increasing positive ID order, followed by optional application data. Read them with the matching [Reader methods](../sdk/ui/src/database.rt). The header, records and tail together must fit in 64 KiB, including the application version. This is an indexed record store, not a SQL console. The whole snapshot is validated at load and compared on save; only changed records and metadata are written. Commits run on the native event thread. Don't save on every drag.

The Android SQLite API owns `databases/rattle.db`. Schema 2 adds an index on `(bucket,id)` to schema 1. Migrations and writes are transactional. Unknown schema versions, malformed records and checksum errors fail closed. A legacy `files/rattle.data` snapshot is imported only if no database state exists and the model accepts the old format. The old file is not deleted. Storage is private, not encrypted by the SDK. Don't switch storage backends or downgrade an installed app without a migration plan.

An app that implements `store_failed` can return `true` to render a recovery screen after a rejected snapshot save. Without a handler the host stops rather than claiming a successful save.

For a larger journal, use [paged queries](../sdk/ui/src/database.rt) as in [Atlas](../examples/atlas/journal.rt). Start with `database_open`, return `Reply::RENDER.database(id)` and serialize a `Query` in `request`. Use `database::page` in `completed`. The first open upgrades the snapshot to schema 3 transactionally. **Do not downgrade**: the snapshot path cannot replace a paged database. An Android instance snapshot still has a 64 KiB limit; store only the current page, cursor, pending operation and draft. Hosts without SQLite retain the 256-trip snapshot limit in Atlas.

The worker serializes operations. Wait for a completion before sending the next mutation. Use the revision from the accepted page: a stale revision is a conflict, not permission to overwrite newer data. Atlas offers a reload instead of replaying the edit. Cursor reads seek by ID or by bucket and ID. Substring search scans a stored search projection; it does not load all records into the model. Each direction has a 32 KiB message limit, including up to 64 rows per page, 4096 bytes per record and 8192 bytes of metadata. Transactions are atomic, but an unacknowledged write may or may not have committed after process death.

### Android system requests

Enable only the booleans you use in `rattle.toml`: `camera`, `gallery`, `location`, `notifications`, `maps`. Any one of them adds a framework-only `NativeActivity` subclass and DEX for Android callbacks. The model, views and event handlers stay in Rattle. Without these options a native app requires no DEX. Camera capture grants temporary access to one private file; neither capture nor gallery selection requests camera or broad storage permission. Imports are limited to 8 MiB each, downsampled to at most 1024 px, and stored in a private library limited to 512 photos or 128 MiB. Remove unused photos only after committing their replacement.

Use `Reply::RENDER.device(id)` and one [device request](../sdk/ui/src/device.rt) in `request`. Handle `device::response` in `completed`, including cancellation, denial, unavailable services and disabled features. Request location or notification permission from a user action first, then chain the corresponding operation after `Granted`. Approximate location is a valid result. Device requests have their own replaceable lane. They cannot undo a notification, external intent or system dialog already sent.

### Designing a scene

Start with `rattle new poster --template studio`. [The live example](../examples/studio.rt) combines layout, editable state and a procedural illustration without bitmaps or a platform view per shape. Scene elements borrow their children; the layout pass emits flat records immediately.

```rust
use ui::controls::solid;
use ui::scene::{Align::*, Element::*, Layer, Weight::*};

let artwork = [
    Layer(0, 0, 200, 120, Surface(solid(0xff142636, 0), &Space)),
    Layer(72, 16, 56, 56, Surface(solid(0xffffd787, 80), &Space)),
    Layer(0, 78, 200, 36, Type(18, Bold, Center, 0xffffffff, "Daybreak")),
];
ui.measured_panel(1, &Pin(420, 0, Center, Start, &Canvas(200, 120, &artwork)));
```

- `Canvas(width, height, layers)` maps design coordinates to the local box. `Layer(x, y, width, height, element)` accepts nested scene elements. Back-to-front order determines overlap. Edges clamp to the box; shadows can extend beyond it. Measured canvases preserve aspect ratio; explicit sizes stretch the artwork.
- `Pin(width, height, horizontal, vertical, child)` aligns a bounded child; zero stretches that axis. `Adaptive(breakpoint, compact, wide)` switches on **local width** in dp. Use `ui.scaled` for breakpoints driven by text size.
- `Type(sp, weight, align, argb, text)` uses system font scaling, clamps to 8–72 sp and supports `Regular`, `Medium` and `Bold`. Use measured rows for large fonts. Single lines ellipsize; canvas coordinates do not resize to fit text.
- `Styled(font, align, argb, text)` adds Android system families (`Sans`, `Serif`, `Mono`, `Condensed`), italics, tracking in thousandths of an em (−64…63) and a 1–8 line budget. Start with `Font::new(16, Medium)`. The installed font and script determine the actual glyphs.
- `Element::Panel(&finish, &child)` accepts a solid or gradient `Panel::new(radius, brush)` or `Panel::glass(radius, blur, tint)`. Glass blurs **earlier draws**, not the child. Draw the background first. Use `.outline(width, brush)` for a gradient edge and `.shadow(Shadow { x, y, softness, spread, color })` for an offset shadow. Dimensions are in dp; colors are ARGB. Backdrop sampling costs an extra render pass. Use an opaque fill when nothing behind the panel needs to show through.
- `Paragraph(sp, weight, align, argb, lines, text)` reserves 1–8 lines. Android's `StaticLayout` wraps and ellipsizes within that budget. Use `ui.section(key, theme, title, detail, lines)` for a heading and supporting copy. `ui.goal_meter(key, theme, label, value, amount, goal)` caps the track at a nonzero goal while keeping the caller's label.
- `Element::Vector(&path)` fills or strokes `Move`, `Line`, `Quad`, `Cubic` and `Close` segments. Supply a nonzero design size, a `Brush` (`Solid`, `Linear`, `Vertical` or `Radial`), a stroke width (zero fills) and blur in design units. An optional even-odd mask clips the blurred result. This is **not** backdrop blur. Limit path and mask to 1,024 commands combined. The cached alpha raster is limited to 2,046 px per axis and blur to 128 px. Recoloring can reuse the same mask.
- `ui.motion_panel(key, height, target, Animation::spring(400, 24), &tree)` animates a passive subtree. A stable key allows a new target to preserve spring velocity. `Animation::tween(240, Easing::EaseOut).delay(40)` uses milliseconds. After `themed_page`, `ui.transition(Transition::SlideLeft, animation)` chooses how the new page enters. Other options are `SlideRight`, `WipeUp` and `FadeThrough`. Disabled system animations snap to the target.
- `ui.shared_panel` takes the same arguments as `motion_panel`. Give a passive panel the same unique key on two pages. The incoming tree moves from the previous pose above both pages; it does not interpolate individual paths or text. `ui.gesture_panel` adds a message and the most recent `Gesture` sample. Its hit area stays in the original slot. Release velocity feeds the returning spring.
- In [Pulse](../examples/pulse.rt), swipe the heading left or tap History to see the landscape move between pages. Selecting a duration changes the next entry, not the total. History lets you undo a session or clear the week. Only the 24-entry log is persistent; there is no automatic sensor tracking or network service.
- For continuous sliders, keep more precision in state than in the label. [Level](../ports/android/bench/level.rt) and Print studio use `max = 10000` and display `(value + 50) / 100` percent. A slider with only 100 steps intentionally ignores movement within a step. The Compose reference likewise rounds the label rather than each gesture delta.
- Put interactive content in a `scene_action`, `tile`, `grid` or control, not a passive layer. Give each action a stable key and at least 48 dp. NativeActivity does not expose an Android accessibility node tree. Validate keyboard, screen reader and large-text requirements before choosing this host.

### Background jobs

[Parcel search](../ports/android/bench/dispatch.rt) builds and filters 50,000 labels off the Activity's input thread. `Reply::RENDER.run(id)` requests a job (nonzero 24-bit ID, incompatible with `clear`). `request` writes a snapshot on the app looper. Static `work` reads it on a dedicated thread without access to the model, writes the result, then `completed` runs on the looper and returns a normal render or quiet reply. Consume the entire input in each callback. Request and result each have a 32 KiB limit; invalid payloads fail the transaction.

NativeActivity creates up to four independent workers on demand. `run`, `http` and `cancel_job` address lane zero. Use `Reply::RENDER.run_on(0, 1).http_on(1, 2)` for parallel work and `cancel_on(1)` to cancel one lane. Use `run_in(group, lane, id)` and `http_in(group, lane, id)` to bind work to a nonzero group; `cancel_group(group)` invalidates that group across lanes. A reply has room for four commands. Use distinct job IDs when results need to be distinguished.

A newer request on the same lane or a page change invalidates older results. Override `Application::task` instead of `work` for long computations: poll `task.cancelled()` between chunks and return immediately if set. This is cooperative, not preemptive. Teardown joins workers and hot reload will not unload an active model. Cancellation cannot undo database writes or effects at a remote server. These jobs are neither a durable queue nor an Android background service.

Set `internet = true` in `rattle.toml` to request Android's INTERNET permission. Use `Reply::RENDER.http(id)` and serialize one `ui::http::get`, `post` or `download` in `request`. Read `http::response` in `completed` and inspect the status before parsing the body. `Reply::RENDER.cancel_job()` invalidates pending results, not side effects at the server. A newer job replaces the old one. HTTPS uses Android's trust store. There are no automatic redirects. Add `cleartext = true` only for development against an HTTP endpoint.

[Atlas weather](../examples/atlas/weather.rt) uses `ui::json::parse`, which validates a complete UTF-8 document with at most 16 nested containers. `get` and `at` scan borrowed input; ambiguous keys return `None`. Numbers retain their source spelling. `text::<N>()` decodes escapes into bounded UTF-8, and `json::quote` writes a quoted string to a byte vector. An in-memory response is limited to 32,759 bytes. A download streams at most 64 MiB into private `files/downloads/` and replaces the requested file only on complete success. Exercise the [loopback tests](../ports/android/tests/http_device.py) on a disposable emulator.

### Native lifecycle tests

For the [input and process-death check](../ports/android/tests/native.py), use an unlocked, disposable Android 11 emulator in portrait at 750×1500, 320 dpi, light mode and default font scale. The test installs Level and Catalog, kills their background processes and checks the restored slider, label, Reset button and last page of parcels.

```sh
./ports/android/apk.py --native ports/android/bench/level.rt
./ports/android/apk.py --native ports/android/bench/catalog.rt
python3 ports/android/tests/native.py emulator-5554
```

### Experimental Vulkan renderer

Use `--native --vulkan` on a Vulkan 1.0 device. The APK contains the [Vulkan backend](../ports/android/vulkan.c) and SPIR-V compiled with the pinned NDK's `glslc`, **not** a second copy of the GLES renderer. Initialization errors stop the app and appear under the `Rattle` logcat tag. There is no automatic renderer fallback. Instance creation overlaps window setup. A clean detach releases the surface and swapchain; a compatible replacement can reuse the device, pipelines, textures and vertex data. Low memory while detached, an incompatible window or a rendering error discards these resources.

```sh
for app in freight level catalog; do
  ./ports/android/apk.py --native --vulkan "ports/android/bench/$app.rt"
done
adb install -r build/android/freight-native-vulkan.apk
adb shell am start -n org.oxura.rattle.scene.freight/android.app.NativeActivity
python3 ports/android/tests/native.py emulator-5554 --vulkan
```

[Air freight](../ports/android/bench/freight.rt) exercises 120 retained cards, vector images, multilingual labels, shadows, progress bars and animated page changes. Open a flight, drag its load through single, double and triple digits, return, then use End and Home. The changed load should persist. Repeat without `--vulkan` to compare the same scene on GLES. Both builds use the same application ID and replace each other. For x86-64 add `--abi x86_64 --llvm "$translator"` to the build and `--abi x86_64 --llvm` to the test. `--native-text` works with either renderer.

### Optional native text

For single-line scene labels on API 29+, try the [native text backend](../ports/android/text.c). Run the setup once per ABI with Bash, curl, CMake and Ninja on the Android build host. It downloads checksum-pinned sources and builds static objects under `build/android/text` (ARM64) or `build/android/text-x86_64`. The FreeType build registers TrueType, OpenType/CFF and grayscale rendering, not legacy bitmap formats or auto-hinting. APK builds remain offline.

```sh
./ports/android/setup-text.sh
./ports/android/apk.py --native --native-text examples/pocket.rt
adb install -r build/android/pocket-native-text.apk
```

This option raises the minimum SDK of **this APK** to 29 and increases its size. It does not change the package ID. Combine it with `--llvm` for a `-native-llvm-text.apk`. For device tests, build Level and Catalog with the same options and pass `--native-text` to `ports/android/tests/native.py`. The test also exercises the shaper in a temporary NativeActivity without calling Android's Java layout or the GPU. The NDK font matcher needs an initialized application process.

[SheenBidi](https://github.com/Tehreer/SheenBidi) resolves script and visual runs. Android's NDK font matcher chooses installed fonts, [HarfBuzz](https://github.com/harfbuzz/harfbuzz) shapes the runs, and [FreeType](https://freetype.org/) rasterizes glyphs. The activity owns the glyph cache. A low-memory event releases it. The renderer reuses the existing alpha atlas, not a second GPU texture. This is not a rich text editor or a color emoji renderer. Android still handles icons, truncated or unsupported lines, color fonts and runs outside the native limits (1,024 UTF-8 bytes, 64 spans, 512 glyphs). The platform layout handles a whole line on fallback, not individual characters. Font metrics and hinting can differ from the default renderer.

This variant is based in part on the work of the FreeType Team. Portions of this software are copyright © 2025 The FreeType Project (www.freetype.org). All rights reserved. The APK includes third-party notices in `assets/NOTICE.text`.

### Optional Android LLVM experiment

The default build needs neither Rust nor an LLVM translator. `--llvm` selects the experimental backend for both the Rattle model and the GPU renderer. It works with the standard Android host (`-llvm.apk`) and with `--native` (`-native-llvm.apk`). The host determines whether the APK contains DEX, not the compiler backend.

To compare backends, build a separate copy of [roscopeco's translator](https://github.com/roscopeco/rattle/tree/5a4ea32c0131410eeeecd852e735c43165920990/port-macos/rattle-arm64) with a Rust toolchain supporting edition 2024. Run these commands from the repository root, after the ordinary ARM64 setup:

```sh
work=$(mktemp -d)
git init -q "$work/upstream"
git -C "$work/upstream" remote add origin https://github.com/roscopeco/rattle.git
git -C "$work/upstream" fetch --no-tags --depth=1 --filter=blob:none origin 5a4ea32c0131410eeeecd852e735c43165920990
git -C "$work/upstream" checkout FETCH_HEAD -- port-macos/rattle-arm64 LICENSE NOTICE
port="$work/upstream/port-macos/rattle-arm64"
patch --fuzz=0 -d "$port" -p1 < ports/android/llvm.patch
cargo build --release --frozen --manifest-path "$port/Cargo.toml"
translator="$port/target/release/rattle-arm64"
./ports/android/apk.py --llvm "$translator" ports/android/bench/catalog.rt --probe ports/android/tests/catalog.c
./ports/android/apk.py --native --llvm "$translator" examples/pocket.rt --probe ports/android/tests/pocket.c
adb install -r build/android/pocket-native-llvm.apk
adb shell am start -n org.oxura.rattle.scene.pocket/android.app.NativeActivity
```

For a given host, both backends use the same package ID, signing key and app data. Installing the LLVM APK **replaces** the direct build on the device. To exercise NativeActivity input and restoration, build `ports/android/bench/level.rt` and `ports/android/bench/catalog.rt` with `--native --llvm "$translator"`, then run `python3 ports/android/tests/native.py emulator-5554 --llvm`.

To target an **x86-64 Android emulator**, rebuild the translator with the current patch. Both Android hosts and the optional native text stack support this ABI. The suffix `-x86_64` goes just before `.apk`. Installing a different ABI of the same app and host replaces the previous APK.

```sh
./ports/android/apk.py --abi x86_64 --llvm "$translator" ports/android/bench/catalog.rt --probe ports/android/tests/catalog.c
adb install -r build/android/catalog-llvm-x86_64.apk

./ports/android/setup-text.sh x86_64
for app in level catalog; do
  ./ports/android/apk.py --abi x86_64 --llvm "$translator" --native --native-text "ports/android/bench/$app.rt"
done
python3 ports/android/tests/native.py emulator-5554 --abi x86_64 --llvm --native-text
```

`--llvm --probe` compares standard output with a separate direct ARM64 build under QEMU. The LLVM model runs under QEMU for ARM64 and directly in a sandbox with static Bionic for x86-64 on a Linux x86-64 host. Both use the same sources, including any `--c-source` extensions compiled for each ABI. Keep custom probes deterministic. The included probes compare event arguments, replies and returned frame or snapshot bytes, not private model memory. The catalog normalizes the variable elapsed time in its benchmark labels. This comparison covers only exercised inputs, not the Android host, GPU or all possible programs.

This path translates the original MIR, not the direct emitter's optimized assembly. The Rattle linker checks the entry and foreign calls and supplies each import's actual C symbol. The patch adds an Android entry and target triple, drops Apple CPU tuning for Android and keeps the existing Darwin mode. NDK Clang uses `-O2`; `--no-optimize` is not supported here. The [Bionic adapter](../ports/android/llvm.c) supplies the page, wait and reporting operations used by this path. Translation diagnostics fail the build rather than selecting another backend. Neither backend is verified by AnTT. Do not assume support for arbitrary operating system services, identical allocator behavior or equivalent performance on a physical device.

### Application SDK

Use the same `Application` for Android and [model tests](installation.md#test-the-app-model-without-android). The SDK keeps UI state, persistence and external work separate:

- **State.** `Snapshot::Session.write(&app, &mut bytes)` calls `save`; `Snapshot::Stored.write` calls `store`. Both include `Application::VERSION`, have a 64 KiB limit and return the byte count or `None`. `Snapshot::restore::<App>(&bytes[..n])` rejects the wrong version, a rejected model or unconsumed input. Keep resumable drafts in the session and committed data in the store. Call `Reply::save()` on a reply that needs persistence.
- **Navigation.** `Navigator<N>::try_push` leaves a full stack intact. `save` encodes a one-byte depth and route IDs; use at most 255 entries for serialization. `Navigator::read` validates capacity and calls your predicate on the complete nonempty path. Validate parent-child relationships and restored record IDs before use. [Depot](../examples/depot.rt) resumes its editor after rotation but opens at the list after a cold disk load.
- **Localization.** `Screen::locale()` reads the primary Android language and region, independent of `Screen::rtl()` and the saved data. `ui.locale().text("Color", &[("en-GB", "Colour"), ("ru", "Цвет")])` prefers a language-region match, then language, then the explicit fallback. Only two-letter ASCII language and region codes are supported. `Locale::plural` covers integer cardinals for English, Russian, Ukrainian and Arabic; other languages use English rules. It is not a general formatting or translation service.
- **Background work.** Keep a `Batch::new()` in the model. Return `batch.http(first, count, lanes)` or `batch.work(first, count, lanes)` to run consecutive nonzero 24-bit IDs on up to four lanes. Each completion must consume its payload. Call `batch.complete(id)` before mutating results; `None` means the ID is not outstanding. Return the continuation to submit the next job in that lane. Once `!batch.running()`, persist the combined result if needed. Return `batch.cancel()` to stop outstanding work. Do not share its lanes with unrelated requests or serialize pending jobs. Only the Android host can distinguish successive generations of the same ID.
- **Device and media.** `device::Request` pairs an encoder (`write`) with a checked decoder (`read`). A permission grant cannot be mistaken for a photo. Keep private references as `device::Photo`, validate restored names with `Photo::parse`, and delete an old image only after the replacement has committed and no other record references it. Parsing does not check file existence. See [Atlas](../examples/atlas/travel.rt) and the [manifest permissions](#android-system-requests).

### Android standard library

The Android linker uses the pinned Rattle interfaces and layouts with [target-specific `std` bodies](../ports/android/std.patch). The direct emitter, hot reload and optional LLVM translator consume the same inputs. Rebuild with `./ports/arm64/setup.sh` after changing the patch. The compiler host, `rattle test` and proof environment keep the original libraries.

- `vec![42; n]`, `vec![0; n]` and `extend_zeroed` use the program allocator. They do not query the standalone Linux heap for cached blocks. Large allocations can still fail; guard sizes from untrusted input.
- `assert!`, `assert_eq!`, `expect` and `panic!` abort the process on failure. The compiler's bounded report goes to stderr; Android logging forwards the location, not the panic payload. There is no unwinding, buffered console or user panic hook in the app model.
- This is not a port of every `std` API. General indirect calls, user-defined writable statics, thread-local storage and standalone Linux system calls are still outside the Android model ABI. Type checking alone cannot establish that an app will link. The Android adaptation and generated machine code have not been formally verified.

### Rattle UI application model

- Export `pub struct App` and implement `ui::Application`. `init` creates a fresh model. The model may own `Vec` and `String`; only messages must be `Copy`. The shared entry point installs a Rattle allocator backed by Android libc and drops the model when the activity is destroyed.
- `view` describes the stable part of the current [screen](../sdk/ui/src/screen.rt). `body` optionally describes an independently refreshed section below it. Extract reusable pieces as `Component<Message>`. Key interactive controls by identity, not display order, with unique integers from 1 to 16777215. `accessory` follows a checkbox or secondary button. A `submit` button names a preceding field; Enter submits the same field.
- For a frequently changing integer label use `ui::Text::<4>::number("", value, "%")`, as in [Level](../ports/android/bench/level.rt). It formats a `u32` without a heap allocation and returns `None` if the full label including both affixes exceeds the UTF-8 byte limit.
- `page` must come first when using multiple screens. Changing its ID replaces the native controls. Keep navigation state in the application; `back` binds Android Back and a visible action to the same message. `focus` requests the keyboard on entry. `edit` seeds a live field on mount; keep changes in the model if drafts must survive navigation. `date` opens the system picker and returns a calendar date as `YYYYMMDD`.
- `update` receives a typed `Event`. `Reply::RENDER` refreshes both sections. Use `Reply::BODY` only if the header and its bindings remain valid. `Reply::QUIET` skips rendering. Chain `.clear(field_key)` to clear a draft or `.save()` to request a durable write. The host skips decoding unchanged labels. This is explicit invalidation, not automatic dependency tracking.
- `save` and `restore` handle Android instance state. Opt into private storage with `persistent()` and implement `store` to exclude transient state from the disk snapshot. Both formats use `Writer`, `Reader` and `VERSION`; validate fields before accepting a snapshot. The host serializes disk reads and writes on a worker, checks size and CRC, and replaces the previous file only after syncing the new one. Writes are asynchronous: killing the process before completion can lose the last edit. An unreadable or incompatible file blocks opening rather than being overwritten. This is not an encrypted database or a multi-process store.

The host reserves 16 KiB for the native model and 128 message slots, 64 KiB of scratch space for a frame or snapshot, and a 64 KiB native stack budget. Heap allocations are separate. Live edits are limited to 4096 UTF-8 bytes, other submissions to 16384. Invalid keys and frame or snapshot overflow are programming errors. Application-owned writable globals, TLS and the Linux runtime remain unsupported. An abort can terminate the process. No proof covers the ARM64 emitter, JNI, UI or APK.

In Today, use **Projects** to create a project and **Search** to find tasks across projects. **Edit** stages title, project and due date changes until **Save changes**. The example bounds the snapshot to 256 tasks and 32 projects, with ten tasks rendered per page. Clearing completed tasks affects only the selected project.

### Android native calls

Use `unsafe extern "C"` for direct, fixed-signature imports. The [scalar emitter](../ports/arm64/src/scalar.rt) reads the original compiler's crossing metadata. It supports up to 16 arguments: signed or unsigned 8/16/32/64-bit integers, pointer-sized integers, raw pointers, `f32` and `f64`. Return one such value or `()`. The adapter assigns integer and floating-point registers independently and passes excess arguments on the stack. Aggregates, slices, variadics, callbacks and unwinding across the boundary are unsupported. This does not enable foreign calls in standalone Linux or macOS builds.

The NDK linker resolves symbols, not C types. Match headers, lifetimes, alignment and ownership yourself. Only use trusted sources. The APK can call Bionic, Android, log and GLESv3 functions, or link additional C translation units with repeated `--c-source` options. See the [Rattle calls](../ports/android/tests/ffi.rt) and [C definitions](../ports/android/tests/foreign.c):

```sh
./ports/android/apk.py ports/android/tests/ffi.rt --c-source ports/android/tests/foreign.c --probe ports/android/tests/ffi.c
```

The optional probe links the app and its C sources against static Bionic under QEMU. Imports that require an Android system service or driver need an Android device instead. The separate GPU object runs only on Android.

### Drawing a list in Rattle

[Gate checks](../examples/rounds.rt) uses a whole screen of `panel` and `tile` items. Give each item a unique stable key and a height in dp. A tile has a single toggle action, not multiple independent buttons. Use `ui.width()` for the available width and `ui.scaled()` to reserve space for large fonts. [Rows and columns](../sdk/ui/src/scene.rt) allocate fixed spans and gaps first, then divide the remainder between zero-span cells. Sizes are clipped to the parent. Nest at most 16 levels. Labels are single-line; allow enough space or Android will ellipsize them.

Use `Reply::RENDER` for structural changes. For presses, toggles, sliders and native editor submissions, `Reply::PATCH` calls `redraw(changed, ui)`; by default this calls `view` with the original message in `ui.changed_control()`. Emit the initiating key exactly once and only its dependent rows, keeping their keys and kinds. Omit page, layer and overlay boundaries. Each emitted action gets a new token; unrelated rows retain their bindings. A sheet patch cannot change its background. Rebuild the full scene to change grouped tabs or navigation. Don't mix scene commands with ordinary widgets or body-only updates. The full display list must fit in 64 KiB with up to 128 actions.

Scenes require **OpenGL ES 3.0**. A dedicated render thread runs the [Rattle EGL driver](../ports/android/src/egl.rt) for the lifetime of each `SurfaceView` surface. Native `AChoreographer` callbacks pace animations; input can wake the renderer directly. The [Android host](../ports/android/src/SceneGpu.java) shapes text, loads shaders and records visible primitives and transitions. [Rattle](../ports/android/src/geometry.rt) transforms rows, aligns masks and packs 40-byte instances in place. The [renderer](../ports/android/src/gpu.rt) consumes a bounded command stream for render targets, clipping, textures, blending, blur and instanced draws. A warm frame that fits in the buffer needs one submission including swap. Atlas recycling or a full buffer requires additional submissions. Text is tinted, including emoji. The ordinary widget path creates no scene GL context.

The APK includes both the model (`librattle.so`) and the renderer (`libscene.so`). Widget-only apps do not load the renderer. The GL thread loads it when the first scene surface is created. A page transition uses two quarter-resolution RGBA8 textures. The renderer deletes them when the transition ends or is cancelled. Actual memory reclamation is driver-dependent.

For a large read-only list, end a full page with `ui.text_list(count, height_dp)` and implement `Application::list_row(index)` for the current ordering. Don't combine it with a navigation bar, overlay or `PATCH`. Only visible rows and a small prefetch window are materialized. Up to 64 length-prefixed UTF-8 labels per request must fit in 64 KiB. The full height in pixels must fit Android's signed scroll coordinates. Home, End and Page Up/Down work without traversing intervening rows.

[TextList](../sdk/ui/src/search.rt) stores UTF-8 labels contiguously. Literal, case-sensitive searches preserve row order and duplicates. Extending a query can reuse previous hits. A fresh scan of a short query screens up to 64 positions at once, verifies the interior bytes and rejects matches across rows.

Call `index_pairs()` to trade memory (128 KiB plus posting lists) and construction time for faster repeated searches. Pairs in a shared row prefix are indexed once for the full range. Each byte pair stores its first run of consecutive row IDs as a range and any remaining IDs individually. Sparse IDs through 65,535 use 16 bits; larger IDs use 32. A two-byte query reads the posting directly. Longer queries verify the full match using the shortest posting or the previous result. When both are dense, short queries can use a contiguous vector scan instead. Appending a label updates both the index and the current result.

In a `scene_only` app, opt into `scene_worker()` for background cold initialization and press events. Input is suspended during a transaction. Save and close wait for it to finish. Model restoration from an Android instance-state bundle and visible row lookup are synchronous: keep them cheap.

Scenes request the highest supported same-resolution mode up to 120 Hz without lowering an already higher mode. Android controls the actual rate. Frames are requested on demand, not on a fixed timer. Sliders track the pointer from touch-down and restore the original value on cancellation or vertical scrolling. Treat changes as a preview; commit irreversible work separately.

Use `Surface(Material { from, to, radius, shadow }, &child)` for an ARGB gradient with rounded corners and a soft shadow. `Inset` reserves horizontal and vertical space. Use `scene_page(id)` first on full frames and `scene_action` for buttons. Changing page IDs slides the incoming screen over a blurred image of the outgoing one. Set `back` on at most one action to support system Back and a right swipe. Each item is a single accessibility node. Scroll by dragging, with a mouse wheel or using the keyboard; use Enter or Space to activate the focused row. The [Rattle recognizer](../sdk/ui/src/gesture.rt) distinguishes taps, vertical drags and swipes, and cancels multi-pointer sequences. Android supplies inertial scrolling and the animation clock. Disable system animations to skip animated transitions and flings.

In Gate checks, check a gate, choose **Review remaining**, and confirm that the gate is absent. Return to all gates, rotate, and check that the original selection is intact. Persistent applications restore the model and build their initial disk-backed frame on a worker; subsequent event handlers still run on the UI thread.

### Scene components and state

[Pocket](../examples/pocket.rt) is a local savings journal, not a banking client. Choose **Getaway → Add deposit**, drag the slider or tap the track, then choose **Record deposit**. Check the updated total in **Goals** and undo the last deposit in **Activity**. A full goal moves to **Reached**. **Settings → Hide totals** masks totals and history on screen, not the current deposit draft or the stored file. The example has three preset targets, uses whole dollars in $5 steps and makes no transfers.

```sh
./ports/android/apk.py examples/pocket.rt
adb install -r build/android/pocket.apk
```

- Start with `ui.theme()` and `ui.themed_page(id, theme)`. [Theme](../sdk/ui/src/controls.rt) contains editable ARGB colors, radius and spacing. Use `Text` for explicit alignment and tint, `Icon` for a bundled vector, and `Stack` to paint children in order. Set `Application::scene_only()` to true for a GPU-only app: the window then skips Android's separate hardware renderer, not the GLES surface.
- Combine `card`, `action_button`, `switch`, `slider`, `tabs` and `navigation` with keyed scene elements. Use distinct stable keys; each choice reserves a consecutive key starting at the group key. Allow at least 48 dp per choice. Declare navigation last on the base page. A slider reports `Event::Slide` with an integer in `0..=max` (max 1–65535); use the arrow keys or accessibility range actions as alternatives to dragging.
- [Changes](../sdk/ui/src/navigation.rt) tracks assignments made with `set` during one event. `finish()` skips unchanged updates; `commit()` requests persistence for a durable edit. A changed model rebuilds the display list once. The host reuses decoded parts for matching keyed rows, not old action tokens. This is not a dependency graph or a per-field observer.
- `Navigator<N>` keeps up to `N` IDs including the root. Size it for the deepest route. Render the stack in `view` and save the path with transient state if needed. Use `overlay` after the base page for one bottom sheet or centered dialog. Include one Back action (`Button::Cancel`); outside taps, system Back and a downward sheet drag dismiss it. While it is open, the SDK rejects background actions. Don't use tile-only or body-only replies with overlays.

Run the native objects under QEMU with `qemu-aarch64-static` installed:

```sh
./ports/android/apk.py examples/tasks.rt --probe ports/android/tests/tasks.c
./ports/android/apk.py examples/rounds.rt --probe ports/android/tests/rounds.c
./ports/android/apk.py examples/pocket.rt --probe ports/android/tests/pocket.c
./ports/android/apk.py ports/android/bench/catalog.rt --probe ports/android/tests/catalog.c
./ports/android/apk.py examples/warehouse-android --probe ports/android/tests/warehouse.c
```

These checks exercise the application and SDK, not Android views. To test process death, install `tasks.apk` on an unlocked, disposable emulator with a hardware keyboard and run `python3 ports/android/tests/restore.py emulator-5554` using its `adb` serial. This restarts the checklist, kills the background process and checks the restored task, input label and unsubmitted draft.

On Android, add two tasks, mark one complete, hide completed tasks, type a draft and rotate. The filter, pending task and draft should survive. Show and clear completed tasks; the pending task must remain. In the warehouse, ship 3 from the initial 8 held and 10 shipped. Expect 5 held and 13 shipped. Try 6 next: the totals and log must not change. Rotate and reset the batch.

### Forma

From `examples/forma`, run `../../rattle test` and `../../rattle run android` (full NDK). The [offline ledger](../examples/forma/) starts empty. Its new application ID `org.oxura.forma.ledger` leaves the earlier synthetic demo and its data intact. No migration of generated purchases or conversion of their opening balances is implied.

Select USD, EUR or JPY. Add income before spending or transferring. Enter a description, Gregorian date (`YYYYMMDD`) and a whole number of cents or yen. Checking and Savings are independent in each currency. No floating point, exchange rates or cross-currency totals. Tap a weekday for the all-time expense total. Budgets are advisory all-time limits per currency and category across both accounts, not monthly forecasts. Zero disables a limit. Activity lists all currencies by descending posting ID, 16 records at a time. Apply a literal description search or category filter. Open a row to correct its amount, account, description or date. Reverse a transfer with a separate transaction.

`Query::put_with_metadata` commits the record, cash balances and aggregates under one SQLite revision. A conflict or unknown outcome requires a reload, not an automatic replay. Only the requested page is decoded. ID and category seeks use indexes. An explicit substring search computes matching totals with an ASCII-case-insensitive scan; do not expect constant-time text search.

**Import & export** uses `documents = true` and the Android system picker. The export is plaintext, not encrypted or authenticated. Use a private destination. [Format](../examples/forma/exchange.rt): UTF-8, LF endings, tab-separated `Forma/1` header with 12 budget limits, then consecutive ID, date, currency, account, category or operation, minor units, description (1–64 bytes, no ASCII controls). The final row carries a count and a rolling checksum. Restore only to an empty ledger without budgets. The app rebuilds totals from records, checks balances, then publishes staged rows and metadata together. Interrupted staging remains private and invisible; starting a fresh restore replaces it. Discard partial exports. The import needs extra disk space for staging and the final SQLite transaction.

```sh
# Run from the repository root; requires QEMU, a C compiler, SQLite and zlib headers.
python3 -B ports/android/tests/database.py --forma 100000 1000000
```

The ARM64 model runs under QEMU against the shared Android SQL implementation on host SQLite. The probe supplies document chunks instead of opening a picker. It checks every exported byte via a streaming checksum, balance changes, pagination, filtering, storage failures and interrupted transfers. It is not a phone benchmark.

After [proof setup](verification.md), run `python3 examples/forma/verify.py` from the repository root. It checks the exact transfer module in a small executable with the default AnTT tactic and rejects six compiling mutations under unchanged contracts. The proof covers the pure debit, credit and revision rules, including rejection and conservation. It does not establish Android, storage, UI, compiler or whole-application correctness.

For a side-by-side run, use the [frozen 30,000-purchase workload](../ports/android/bench/formaRattle/) that matches Compose, not the new ledger. Use JDK 17, the full SDK and a warm Gradle dependency cache. The benchmark builds separate application IDs in a new directory. It restricts both APKs to the same ABI, uses R8 for Compose and selects the direct backend for ARM64. Use `--abi x86_64` with the LLVM translator for an x86-64 emulator. Build time includes signing and all work after each build command starts, not key generation or source staging. SDK and Gradle caches are not cleared.

```sh
gradle -p ports/android/bench :formaCompose:assembleRelease
python3 -B ports/android/bench/forma.py build /tmp/forma-run --abi arm64-v8a
python3 -B ports/android/bench/forma.py run /tmp/forma-run SERIAL --runs 3
python3 -B ports/android/bench/forma.py run /tmp/forma-run SERIAL --runs 1 --windows 5 --seconds 61
```

Use a dedicated unlocked portrait device (API 30+, default text scale, four complete list rows visible) with USB debugging enabled and a stable refresh rate. No root, trace upload or APK replacement. The harness needs shell access to UI Automator, process counters and SurfaceFlinger presentation history; some vendor builds restrict them. It refuses existing test packages, installs the two builds, clears only their test data, and removes both and the input driver on exit. Run only locally built artifacts.

`activity_ms` is Android’s cold launch milestone. `tap_to_buffer_ms` starts at injected touch-down and ends at the first subsequent presentation, not necessarily the completed transition. `sum_cpu_ns` adds both worker thread CPU times for the second aggregation (including Rattle packet decoding, excluding scheduling). Clocks are inserted only in the staged copies. The two apps share amounts, ordering, query semantics, chart totals, row heights and touch trace, not identical toolkits or SQLite schemas. Inspect all runs, including slow ones. `cpu_one_core_pct` uses process CPU ticks over wall time; `--host-gpu /sys/class/drm/cardN/device` samples supported Linux emulator hosts only, never phone GPU utilization. PSS growth is a warning signal, not proof of a leak. At least four windows enable a sustained-growth check after warm-up (`--max-growth-kib`); `--max-p99-ms` optionally enforces a per-window frame interval budget. CI also checks allocations, batch and upload budgets without timing the runner.

### Atlas comparison app

Build `gradle -p ports/android/bench :atlasCompose:assembleRelease` and a signed release of `examples/atlas` for the device's native ABI. The [Compose reference](../ports/android/bench/atlasCompose) uses the same six images, a private SQLite journal, eight-row pages, trip editor, forecasts and system actions. Test both on the same device with the same data. The reference uses Android widgets for text entry, a different SQLite schema and Android's own location and photo APIs; it is a workload comparison, not a claim of identical rendering, storage durability or framework overhead. `am start -W` measures Android's launch milestone, not the time until the last photo appears.

The reproducible workload uses a **disposable**, rooted API 30 x86-64 emulator at 750×1500, 320 dpi, default font size, light mode, with the software keyboard enabled. Build the Linux LLVM translator and push `pulse.jar` as described below. Warm the Gradle cache first. Choose a new directory:

```sh
python3 -B ports/android/bench/atlas.py /tmp/atlas-run --abi x86_64
adb -s "$ANDROID_SERIAL" root
python3 -B ports/android/bench/atlas_run.py "$ANDROID_SERIAL" /tmp/atlas-run --runs 3
```

Only temporary copies use the comparison application IDs and a loopback HTTP fixture over `adb reverse`. The runner alternates launch order, scrolls through the illustrated list, opens Lake Bled, requests a forecast, saves a trip and checks SQLite after stopping each app. It leaves screenshots and the two test databases in the chosen directory. The launch clock is Android's `TotalTime`; tap latency is the next application buffer, which may show press feedback rather than a finished transition. These tests do not measure real network latency or ARM phone performance.

For sustained scrolling, add `--scroll-seconds 31` (an odd number so the gesture ends away from its starting point). Rebuild `pulse.jar` first. The runner reads overlapping SurfaceFlinger histories, rejects refresh changes or lost history, and reports actual presentation rate, P95/P99 intervals, gaps over 1.5 refresh periods and estimated empty refresh intervals. A gap is not proof of a missed rendering deadline. Process CPU includes all threads; 100% means one core. On Linux `--host-gpu /sys/class/drm/card1/device` optionally samples whole-host GPU busy time and, when available, board power. These include other programs and cannot measure Android app energy consumption.

### Compare Android build times

With JDK 17, Gradle 8.11, `ANDROID_HOME` and the SDKs below, populate the Gradle dependency cache once. Run from the checkout root on a local filesystem that supports inotify:

```sh
gradle -p ports/android/bench :javaViews:assembleDebug :views:assembleDebug :compose:assembleDebug \
  :javaViews:assembleRelease :views:assembleRelease :compose:assembleRelease
python3 ports/android/bench/builds.py
python3 ports/android/bench/builds.py --watch
python3 ports/android/bench/builds.py --release
```

The benchmark copies the Level sources to a temporary directory. Each sample edits the same visible action and measures wall time through completion of a signed APK. Initial compilation and one warm-up edit are excluded. The runner rejects unchanged native/DEX payloads and independently checks each signature outside the timed region. Gradle runs offline with a daemon and configuration cache. Debug is the default. `--watch` pairs the foreground Rattle builder with Gradle continuous mode and zero quiet period. `--release` tests optimized builds instead, using an ephemeral Rattle signing key and the reference projects' R8 and test signing configuration. None of these tests measure installation, startup, clean CI builds or raw language speed.

### Compare Android runtimes

The optional [benchmarks](../ports/android/bench) use Java Views, Kotlin Views and Kotlin Compose reference apps built with R8 and local debug signing. Neither Gradle nor the reference apps are dependencies of Rattle. Use Gradle 8.11, JDK 17, SDK platforms 35 and 36, and an unlocked disposable API 30 emulator in portrait with the default font scale. Set `ANDROID_SERIAL` to its adb serial.

- **Level** compares four implementations of a 0–100 slider, percentage and Reset action. Start at 25%, move into the 70s and reset. To add NativeActivity as a fifth case, install [Level without DEX](#nativeactivity-without-application-dex) and pass `--native` to `measure.py`. This mode locates the thumb, track and Reset button in RGBA8888 screenshots. Use portrait, light mode, default font scale and no overlays.
- **Parcels** compares Rattle, Java Views and Compose. Each process builds 50,000 labels (`Parcel 1` through `Parcel 50000`). **Find 42** performs a fresh substring scan. All three implementations retain all 2,475 matches in order for scrolling. Java and Kotlin keep references to strings; Rattle keeps row IDs. `scan_us` measures selection, not construction, dispatch, layout or presentation. `scroll_p95_ms` is the 95th percentile of observed presentation intervals during a swipe. Rebuild the reference APKs before comparing: earlier versions retained only 512 matches.
- **Parcel journey** adds Kotlin Views. [The runner](../ports/android/bench/journey.py) verifies a cold launch, the filtered result count, opening Parcel 42, advancing to Parcel 142 and returning with system Back. It checks the resulting screen after each step, outside the timing interval. `*_present_ms` measures input injection to the next app buffer, which can be press feedback. Rebuild `pulse.jar` and all four catalogs together. This uses the standard Rattle activity, not the DEX-free host.
- Run `python3 ports/android/bench/measure.py emulator-5554 --index` separately to measure the Rattle catalog's **Build index**, **Find 42** and **Refine to 420** actions, including PSS before and after construction. The index is optional, discarded on recreation and never built by `--catalog`. Rebuild the catalog before measuring: it now displays indexed lookups in nanoseconds. The runner converts them to fractional microseconds in `lookup_us`. Clock overhead matters for such short operations. Do not compare `lookup_us` with another app's full scan as a language speedup.

```sh
bench=ports/android/bench
./ports/android/apk.py "$bench/level.rt"
./ports/android/apk.py "$bench/catalog.rt"
gradle -p "$bench" assembleRelease
adb install -r build/android/level.apk
adb install -r build/android/catalog.apk
for app in javaViews views compose catalog catalogViews catalogCompose; do
  adb install -r "$bench/$app/build/outputs/apk/release/$app-release.apk"
done
platform="$ANDROID_HOME/platforms/android-35/android.jar"
javac --release 11 -cp "$platform" -d build/android "$bench/Pulse.java"
"$ANDROID_HOME/build-tools/36.0.0/d8" --min-api 26 --lib "$platform" --output build/android/pulse.jar build/android/Pulse.class
adb push build/android/pulse.jar /data/local/tmp/pulse.jar
python3 "$bench/measure.py" "$ANDROID_SERIAL" --runs 5
python3 "$bench/measure.py" "$ANDROID_SERIAL" --catalog --runs 3
python3 "$bench/journey.py" "$ANDROID_SERIAL" --runs 3
```

The runner rotates launch order, force-stops only these apps, checks slider and Reset results, and prints JSON samples and medians. `activity_ms` is `am start -W` TotalTime. `first_surface_ms` estimates time from a shell uptime sample to the first presented app buffer (10 ms clock granularity, includes launch overhead). `initial_buffers` counts observed presentations through UI discovery, before any interaction. `release_buffers` counts presentations from slider release to the Reset tap, including intentional feedback animations. PSS is a point-in-time sample after UI discovery. `move_present_ms` and `reset_present_ms` measure from a synthetic MOVE or Reset tap to the next SurfaceFlinger presentation of the app layer. This may be press feedback, not the first changed content pixel or physical touch-to-photon latency.

The `rattle_abis` field reports the installed ABI selected by Android. The runner rejects mixed Rattle architectures. An x86-64 emulator can advertise an ARM bridge even when running a native x86-64 APK. Use `--abi x86_64 --llvm "$translator"` for **all** Rattle apps in that comparison. This avoids instruction translation, not virtualization or host GPU forwarding. Repeat on hardware before drawing conclusions about device performance.

For hardware runs, use a dedicated, unlocked ARM64 test phone with USB debugging, a fixed refresh rate and the same installed packages and `pulse.jar`. Run `python3 ports/android/bench/measure.py "$ANDROID_SERIAL" --native --require-arm64 --runs 5`. The runner reports device properties, rejects detected emulators, non-ARM64 ABIs and native bridges, and requires a unique SurfaceFlinger buffer stream with presentation timestamps. These checks are not hardware attestation. Some Android builds restrict shell input injection or do not expose layer timings. Do not compare runs across different devices or refresh rates.

#### Sustained input

Rebuild `pulse.jar` after changing the input driver. To compare only the installed native Level app and the Kotlin Compose reference on a physical phone:

```sh
python3 ports/android/bench/measure.py "$ANDROID_SERIAL" --duel --require-arm64 --sustain 61 --runs 3
```

Each trial includes an odd number of one-second slider passes (1–599). The driver requests 120 moves per second. Actual duration, presented frames, p95 presentation interval and gaps over 1.5 refresh periods are recorded separately. A gap is not necessarily a missed deadline: repeated input can produce the same integer value. The runner rejects changes in refresh period and detected history overflows. Battery temperature is **not** CPU temperature. Thermal severity and temperature are null on emulators or when unavailable. Use `--power` in a separate run; neither elapsed time nor frame count measures energy.

#### Measure device energy

On a dedicated phone with [ODPM power rails](https://perfetto.dev/docs/data-sources/battery-counters#odpm), rebuild `pulse.jar` as above and install the [Perfetto trace processor](https://perfetto.dev/docs/analysis/trace-processor) on the host. Use a fixed brightness, refresh rate and thermal starting point. Pause background work and compare runs under the same charging conditions.

```sh
python3 ports/android/bench/measure.py "$ANDROID_SERIAL" --native --require-arm64 \
  --power /path/to/trace_processor --runs 5
```

After each normal Level trial, the runner records a separate five-second sweep (250 MOVE events, five passes). It streams the local `android.power` trace to the host and queries it with `trace_processor query --format csv` (tested with v60). The `power` records report device-wide energy in µJ and mean power in mW per rail, not application energy. Compare the **same** rail and duration; rails may overlap, so don't add them. The runner rejects resets, gaps over 750 ms and coverage below 80% of the sweep. `unavailable` means no usable readings, not zero energy. Emulators cannot validate hardware power use.

## WebAssembly

There is no upstream Wasm backend or matching SDK. [WASI](https://wasi.dev/) does not run an x86-64 ELF file. Even with a new code generator, a port would need runtime and filesystem adapters, an isolation design and a separate decision about proof targets. A browser could be a client of a Linux deployment, but this project supplies neither a browser engine nor a public network endpoint.
