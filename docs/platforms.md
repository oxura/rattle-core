# Platforms and remote use

The release runs on **x86-64 Linux with AVX2**. Use an x86-64-v3 CPU, a kernel with working user namespaces, `memfd_create` and `pidfd_open`, and [bubblewrap](installation.md). The installer checks architecture and AVX2, creates a sandbox and type-checks a small program. This is a compatibility probe, not a test of every instruction or proof assumption.

| Client machine | Where the server can run |
| --- | --- |
| Linux x86-64 | Locally with the required CPU and sandbox support. |
| Windows x64 | A suitable [WSL 2](https://learn.microsoft.com/en-us/windows/wsl/compare-versions) distribution or an SSH host. WSL 1 and native Windows are not targets. Keep the project and cache on the Linux filesystem. |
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

Application code lives in Rattle, including the screen, messages and state transitions. The [counter](../examples/counter.rt), [task manager](../examples/tasks.rt), [gate inspections](../examples/rounds.rt) and [warehouse](../examples/warehouse-android/src/lib.rt) share the same [UI library](../sdk/ui/src/lib.rt) and Android host. Java handles the Android lifecycle, native widgets, GPU submission, accessibility, keyboard, file I/O and animation scheduling. An event and its optional disk snapshot share one JNI call when they fit in the same buffer. Larger snapshots use a separate request.

On the [ARM64 build host](#experimental-arm64-builds), install JDK 17 or newer with `javac` and `keytool`. Set `ANDROID_HOME` (default `$HOME/Android/Sdk`) with SDK platform 36, Build Tools 36.0.0 and NDK 28.2.13676358. Run `./ports/arm64/setup.sh` after updating the emitter. No Gradle project or Android Studio is required.

```sh
./ports/android/apk.py examples/counter.rt
./ports/android/apk.py examples/tasks.rt
./ports/android/apk.py examples/warehouse-android
adb install -r build/android/tasks.apk
```

These are local `arm64-v8a` test packages for API 26 or later. The package ID is `org.oxura.rattle.<name>` using the directory basename without `-android`. Use distinct names. The builder signs with a local, disposable `build/android/debug.p12` key and checks the APK signature and 16 KiB alignment. Do not distribute this key or use it to sign releases. A different key requires uninstalling the previous test package first, which removes its data.

To write another app, copy `examples/counter.rt` to `demo.rt` and run `./ports/android/apk.py demo.rt`. Single files get `core`, `std` and `ui` automatically. For more dependencies use an `app` library in the checkout as in the [warehouse project](../examples/warehouse-android/BUILD.bazel). Only the shared Android runtime DEX is cached; changing the Rattle file always rebuilds the native library.

The APK builder runs the original compiler's MIR optimizer and checks that its rewrites match the input bodies before generating ARM64 code. This does not use the x86-only optimizing machine-code backend. Compare with `./ports/android/apk.py examples/tasks.rt --no-optimize` when investigating size or code generation; both commands replace the same output APK. Rebuild the cross-linker with `./ports/arm64/setup.sh` if coming from an older checkout.

### Rattle UI application model

- Export `pub struct App` and implement `ui::Application`. `init` creates a fresh model. The model may own `Vec` and `String`; only messages must be `Copy`. The shared entry point installs a Rattle allocator backed by Android libc and drops the model when the activity is destroyed.
- `view` describes the stable part of the current [screen](../sdk/ui/src/screen.rt). `body` optionally describes an independently refreshed section below it. Extract reusable pieces as `Component<Message>`. Key interactive controls by identity, not display order, with unique integers from 1 to 16777215. `accessory` follows a checkbox or secondary button. A `submit` button names a preceding field; Enter submits the same field.
- `page` must come first when using multiple screens. Changing its ID replaces the native controls. Keep navigation state in the application; `back` binds Android Back and a visible action to the same message. `focus` requests the keyboard on entry. `edit` seeds a live field on mount; keep changes in the model if drafts must survive navigation. `date` opens the system picker and returns a calendar date as `YYYYMMDD`.
- `update` receives a typed `Event`. `Reply::RENDER` refreshes both sections. Use `Reply::BODY` only if the header and its bindings remain valid. `Reply::QUIET` skips rendering. Chain `.clear(field_key)` to clear a draft or `.save()` to request a durable write. The host skips decoding unchanged labels. This is explicit invalidation, not automatic dependency tracking.
- `save` and `restore` handle Android instance state. Opt into private storage with `persistent()` and implement `store` to exclude transient state from the disk snapshot. Both formats use `Writer`, `Reader` and `VERSION`; validate fields before accepting a snapshot. The host serializes disk reads and writes on a worker, checks size and CRC, and replaces the previous file only after syncing the new one. Writes are asynchronous: killing the process before completion can lose the last edit. An unreadable or incompatible file blocks opening rather than being overwritten. This is not an encrypted database or a multi-process store.

The host reserves 16 KiB for the native model and 128 message slots, 64 KiB of scratch space for a frame or snapshot, and a 64 KiB native stack budget. Heap allocations are separate. Live edits are limited to 4096 UTF-8 bytes, other submissions to 16384. Invalid keys and frame or snapshot overflow are programming errors. Use trusted apps only. The [emitter](../ports/arm64/src/scalar.rt) supports a narrow scalar ABI including two allocator imports reserved for the SDK. General FFI, application-owned writable globals, TLS and the Linux runtime remain unsupported. An abort can terminate the process. No proof covers the ARM64 emitter, JNI, UI or APK.

In Today, use **Projects** to create a project and **Search** to find tasks across projects. **Edit** stages title, project and due date changes until **Save changes**. The example bounds the snapshot to 256 tasks and 32 projects, with ten tasks rendered per page. Clearing completed tasks affects only the selected project.

### Drawing a list in Rattle

[Gate checks](../examples/rounds.rt) uses a whole screen of `panel` and `tile` items. Give each item a unique stable key and a height in dp. A tile has a single toggle action, not multiple independent buttons. Use `ui.width()` for the available width and `ui.scaled()` to reserve space for large fonts. [Rows and columns](../sdk/ui/src/scene.rt) allocate fixed spans and gaps first, then divide the remainder between zero-span cells. Sizes are clipped to the parent. Nest at most 16 levels. Labels are single-line; allow enough space or Android will ellipsize them.

Use `Reply::RENDER` for structural changes. After a toggle, `Reply::TILE` calls `view` with the original message in `ui.changed_tile()`. Emit the same keyed tile once and any affected passive panels. Other rows retain their bindings. Don't mix a scene list with ordinary widgets, page commands or body-only updates. The full display list must fit in 64 KiB with up to 128 actions.

Scene lists require **OpenGL ES 3.0**. A single `GLSurfaceView` supplies an EGL context and input, not a view per item. [The renderer](../ports/android/src/SceneGpu.java) batches the visible rectangles and text masks. Android shapes lines into a single-channel atlas on cache misses. It does not draw the scene. Text is tinted, including emoji. This is not a Vulkan renderer. The ordinary widget path, including input fields, does not create a GL context.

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
./ports/android/apk.py examples/warehouse-android --probe ports/android/tests/warehouse.c
```

These checks exercise the application and SDK, not Android views. To test process death, install `tasks.apk` on an unlocked, disposable emulator with a hardware keyboard and run `python3 ports/android/tests/restore.py emulator-5554` using its `adb` serial. This restarts the checklist, kills the background process and checks the restored task, input label and unsubmitted draft.

On Android, add two tasks, mark one complete, hide completed tasks, type a draft and rotate. The filter, pending task and draft should survive. Show and clear completed tasks; the pending task must remain. In the warehouse, ship 3 from the initial 8 held and 10 shipped. Expect 5 held and 13 shipped. Try 6 next: the totals and log must not change. Rotate and reset the batch.

## WebAssembly

There is no upstream Wasm backend or matching SDK. [WASI](https://wasi.dev/) does not run an x86-64 ELF file. Even with a new code generator, a port would need runtime and filesystem adapters, an isolation design and a separate decision about proof targets. A browser could be a client of a Linux deployment, but this project supplies neither a browser engine nor a public network endpoint.
