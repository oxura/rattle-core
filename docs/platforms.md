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

Application code lives in Rattle, including the screen, messages, state transitions and animation durations. The [counter](../examples/counter.rt), [checklist](../examples/tasks.rt) and [warehouse](../examples/warehouse-android/src/lib.rt) share the same [UI library](../sdk/ui/src/lib.rt) and Android host. A Java activity owns the Android lifecycle, native widgets, accessibility, IME and animation scheduling. A small JNI adapter calls Rattle once per action, not per widget or animation frame.

On the [ARM64 build host](#experimental-arm64-builds), install JDK 17 or newer with `javac` and `keytool`. Set `ANDROID_HOME` (default `$HOME/Android/Sdk`) with SDK platform 36, Build Tools 36.0.0 and NDK 28.2.13676358. Run `./ports/arm64/setup.sh` after updating the emitter. No Gradle project or Android Studio is required.

```sh
./ports/android/apk.py examples/counter.rt
./ports/android/apk.py examples/tasks.rt
./ports/android/apk.py examples/warehouse-android
adb install -r build/android/tasks.apk
```

These are local `arm64-v8a` test packages for API 26 or later. The package ID is `org.oxura.rattle.<name>` using the directory basename without `-android`. Use distinct names. The builder signs with a local, disposable `build/android/debug.p12` key and checks the APK signature and 16 KiB alignment. Do not distribute this key or use it to sign releases. A different key requires uninstalling the previous test package first, which removes its data.

To write another app, copy `examples/counter.rt` to `demo.rt` and run `./ports/android/apk.py demo.rt`. Single files get `core` and `ui` automatically. For more dependencies use an `app` library in the checkout as in the [warehouse project](../examples/warehouse-android/BUILD.bazel). Only the shared Android runtime DEX is cached; changing the Rattle file always rebuilds the native library.

### Rattle UI application model

- Export `pub struct App` and implement `ui::Application`. `init` creates a fresh model. The model and its `Message` type must be `Copy`. Use structs, enums, arrays and `Text<N>` for bounded owned UTF-8 strings. `N` counts bytes; `Text::new` rejects oversized input instead of truncating a character.
- `view(&self, ui)` describes the current [screen](../sdk/ui/src/screen.rt). Extract a reusable piece as a `Component<Message>` and call `ui.component(&item)`. Controls can appear, disappear or change position. Give each interactive control a stable, unique key from 1 to 16777215. Use the item's identity, not its current list index. A `submit` button refers to a preceding text or numeric field by key; Enter submits the same field. Never reuse a key for a different draft.
- `update` receives `Event::Press(message)`, `Event::Toggle(message, checked)` or `Event::Submit(message, text)`. The text is borrowed for this event. A numeric keyboard does not validate a paste: parse and validate in the application. Return `Reply::Keep` or `Reply::Clear(field_key)`. The host retains unsubmitted drafts and only sends text on submit.
- `save` and `restore` encode and validate fields using `Writer` and `Reader`. Increment `VERSION` when changing the format. Return `None` on invalid data. A missing, incompatible or rejected snapshot starts fresh. Native memory, padding, pointers and event bindings are **not** saved. This is Android instance state, not durable storage.

Every event runs `view` again. The host reconciles keyed controls and skips decoding unchanged labels. This is not a virtualized list or a signal dependency graph. The current subset has one scrollable screen, a 16 KiB native session (including 128 message slots), a separate 16 KiB scratch area reused for input, frame or snapshot, and a 64 KiB native stack budget. Invalid keys, duplicate controls and capacity violations are programming errors, not silent truncation. Use trusted apps only. The [emitter](../ports/arm64/src/scalar.rt) accepts a fixed scalar ABI, direct calls and immutable bytes. It excludes the Linux runtime, allocation, writable globals, TLS and general FFI. An abort can terminate the process. No proof covers the ARM64 emitter, JNI, UI or APK.

Run the native objects under QEMU with `qemu-aarch64-static` installed:

```sh
./ports/android/apk.py examples/tasks.rt --probe ports/android/tests/tasks.c
./ports/android/apk.py examples/warehouse-android --probe ports/android/tests/warehouse.c
```

These checks exercise the application and SDK, not Android views. To test process death, install `tasks.apk` on an unlocked, disposable emulator with a hardware keyboard and run `python3 ports/android/tests/restore.py emulator-5554` using its `adb` serial. This restarts the checklist, kills the background process and checks the restored task, input label and unsubmitted draft.

On Android, add two tasks, mark one complete, hide completed tasks, type a draft and rotate. The filter, pending task and draft should survive. Show and clear completed tasks; the pending task must remain. In the warehouse, ship 3 from the initial 8 held and 10 shipped. Expect 5 held and 13 shipped. Try 6 next: the totals and log must not change. Rotate and reset the batch.

## WebAssembly

There is no upstream Wasm backend or matching SDK. [WASI](https://wasi.dev/) does not run an x86-64 ELF file. Even with a new code generator, a port would need runtime and filesystem adapters, an isolation design and a separate decision about proof targets. A browser could be a client of a Linux deployment, but this project supplies neither a browser engine nor a public network endpoint.
