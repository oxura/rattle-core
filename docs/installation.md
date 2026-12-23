# Installation and compatibility

## Install the Android SDK

Use the [Android SDK prerelease](https://github.com/oxura/rattle-core/releases/tag/android-v0.2.0-rc.7) for apps. It includes `rattle`, its matching language server and four editable templates. **Do not run the installer template in the source tree.** Only the release installer contains the expected archive hashes.

Choose Linux x86-64 or Windows x64 with AVX2 and 64-bit Python 3.11+. Linux requires bubblewrap with working user namespaces. The Windows compiler is not sandboxed. Use a private directory and trusted projects. For APKs, set `JAVA_HOME` to Java 17 or newer with `keytool`, and `ANDROID_HOME` to your [Android SDK with command-line tools](https://developer.android.com/tools/sdkmanager).

Download `install-android.py` from the release and inspect it before running. To fetch the matching kit and request missing Android packages, run `python3 -ISB install-android.py --setup` on Linux or `py -3 -ISB install-android.py --setup` in PowerShell. Review any license prompts. Omit `--setup` if you just want to edit and type-check apps. Add `~/.local/bin` or `%LOCALAPPDATA%\Rattle\bin` to your PATH.

See [create an app](#create-an-android-app), [offline installation](#move-the-android-sdk-to-another-machine) and [Windows instructions](#windows-x64-android-kit). If you only want the standalone Linux server, use the smaller package below.

## Install a release

On [supported Linux hosts](platforms.md), the base release requires Python 3.11+, bubblewrap with working user namespaces, Bash, curl, gzip, GNU tar and standard GNU utilities (`sha256sum`, `env`, `diff` and `mv`). No package manager, Python dependencies or compiler binaries are installed by the script. See the Ubuntu namespace note below before installing on a restricted host.

```sh
curl -fsSL https://github.com/oxura/rattle-core/releases/download/v0.2.0/install.sh | bash
export PATH="$HOME/.local/bin:$PATH"
rattle-lsp --version
```

By default, the installer creates `~/.local/lib/rattle-lsp/0.2.0/` and a relative symlink at `~/.local/bin/rattle-lsp`. Set `RATTLE_LSP_PREFIX` to an absolute directory in your environment to change the prefix. No privileged installation, shell profile edits or background service. Move the whole prefix or run the archive's `rattle-lsp` launcher in its extracted directory. To uninstall, remove the link if it still points to this version, then remove that version's directory. The optional proof cache is separate.

Upgrading from 0.1.0? Use a separate `RATTLE_LSP_PREFIX` to keep both versions, or check `readlink ~/.local/bin/rattle-lsp` and remove **only the old managed symlink** before installing in the same prefix. The installer will not replace an existing command for you.

### Inspect and install offline

Running an installer fetched over HTTPS trusts that release and its publisher. For a manual installation, download the three files from [v0.2.0](https://github.com/oxura/rattle-core/releases/tag/v0.2.0) into a new directory. Inspect `install.sh` before running it:

```sh
sha256sum -c SHA256SUMS
bash install.sh rattle-lsp-0.2.0-linux-x86_64.tar.gz
```

The release installer contains the SHA-256 of the archive. It checks the digest, extracts to a temporary directory and checks a small project before linking the command. It refuses a conflicting command or a different installation at the same path. Checksums downloaded from the same release are **not** independent signatures.

The base archive includes the server, launcher, proof host, upstream notices and fourteen `.rti`/`.rtc` interface and layout files. It omits `rattle`, `antt`, code generation objects, compiler sources and checked proof libraries. The source checkout's special self-analysis target needs compiler interfaces from a local build; use the checkout launcher for that target.

## Build from source

Use a trusted checkout on **Linux x86-64 with AVX2**, a recent kernel with user namespaces, `memfd_create` and `pidfd_open`, Python 3.11 or later (standard library only), bubblewrap, Bash, curl, Git, GNU tar, gzip and GNU coreutils. Use a case-sensitive Linux filesystem with symlinks. The `language/` tree contains names such as `con.rs` and literal asterisks that Windows-backed filesystems can reject. On WSL, clone inside the Linux filesystem.

These commands target Ubuntu 24.04:

```sh
sudo apt-get update
sudo apt-get install -y git curl ca-certificates python3 bubblewrap
git clone https://github.com/oxura/rattle-core.git
cd rattle-core
./lsp/setup.sh
./lsp/dev.py build
./lsp/dev.py diagnostics --workspace lsp
```

Setup checks the CPU, Python and sandbox before downloading. **Ubuntu 24.04 can deny bubblewrap access to user namespaces even after installation.** Test with `bwrap --unshare-all --ro-bind / / -- /bin/true`. A loopback or namespace permission error requires an administrator-approved policy or another host. Restricted containers often lack this capability too.

The [CI job](../.github/workflows/ci.yml) loads a temporary AppArmor profile for `/usr/bin/bwrap` only on a disposable runner that needs it. That grants the capability to anyone running that executable, not just this project. Do not copy this policy onto a shared host without review. Neither setup script changes host policy. Do not run the server as root or turn off sandboxing.

Run the launcher, **not** `lsp/build/rattle-lsp` directly. The latter expects paths and a project descriptor supplied by the launcher. For example:

```sh
./lsp/dev.py --stdio --workspace examples/warehouse
```

This waits for an LSP client. Use `diagnostics` instead for an immediate JSON result. See [LSP](lsp.md), [CLI and MCP](agents.md) and [project selection](architecture.md).

The server links compiler crates from `language/rattle/`. The default setup downloads the pinned SDK and AnTT executable to `lsp/.toolchain/`, not another source tree. `./lsp/dev.py build` writes to `lsp/build/` and can reuse compiler interfaces. No Bazel, Rust, separate AnTT installation or Python packages are needed for this path. Building rattle-lsp uses the **unproved** upstream build mode.

## Create an Android app

Use the [Android kit](#move-the-android-sdk-to-another-machine) or the Linux x86-64 source checkout above. The standalone language server archive does not include `rattle`. For a physical ARM64 phone, enable USB debugging and authorize the host. From the repository root (skip the first two lines for an installed kit):

```sh
./ports/arm64/setup.sh
export PATH="$PWD:$PATH"
rattle doctor
cd "$HOME"
rattle new my-app
cd my-app
rattle check
rattle build apk
rattle run android
```

`new` creates a directory, never overwriting an existing one. `main.rt` is the root of the `app` library with `core`, `std` and `ui`. Use the [lower-level APK builder](platforms.md#android-apps-experimental) for multi-crate targets, C extensions or the mixed widget host.

Use `rattle new poster --template studio` for the [print studio](../examples/studio.rt). `rattle check` reports compiler diagnostics as JSON and exits nonzero on errors; `rattle lsp` starts the editor server on stdio in the current project. Neither requires Google's SDK. Host tools and UI interfaces must belong to the same kit.

For APKs, install Java 17+ with `keytool` and the [Android command-line tools](https://developer.android.com/tools/sdkmanager). Set `ANDROID_HOME` if the SDK is not in `$HOME/Android/Sdk`. Plain `rattle doctor` checks without downloading. Add `--install-android` to request missing packages from `sdkmanager` and review Google's licenses.

- **Installed kit:** platform-tools, platform 36 and Build Tools 36.0.0. Standard ARM64 apps, including Hot Reload and Vulkan, use the packaged Android host and Build Tools linker. No NDK or Java compiler is needed for the templates.
- **System integrations:** run `rattle doctor --install-android` in the project directory after enabling a capability in `rattle.toml`. The NDK (28.2.13676358) builds the customized host. Use `rattle doctor --full --install-android` to prepare it in advance.
- **Source checkout:** install a full JDK 17+ and the NDK. The checkout builds its own runtime, shaders and signing helper.

To split the [reading log](../examples/reading.rt) into modules, replace `const GOAL: u32 = 30;` in `main.rt` with `mod goals;` and `use goals::limits::GOAL;`. Add `pub mod limits;` to `goals.rt` and `pub const GOAL: u32 = 30;` to `goals/limits.rt`. Changes to the nested constant now reach the app without touching `main.rt`.

The builder takes a private snapshot of regular `.rt` and `.rs` files under the project root. It skips hidden directories and the top-level `build/`, does not traverse directory symlinks and rejects symlinked source files. The compiler, not a scanner of `mod` statements, resolves the crate. Files of other types are not available to source includes. Package images separately with `--images`.

From your app directory, use the checkout's `lsp/dev.py diagnostics --workspace .` (with the full path to the script) or configure your editor to start it with `--stdio --workspace /path/to/my-app`. The [project loader](architecture.md#project-selection) recognizes the app as a library with UI dependencies. This checks Rattle source, not Android packaging, the device or a formal proof. The standalone language server archive does not include the UI SDK.

`run` builds a debug APK, installs it with `adb install -r` and starts `android.app.NativeActivity` or its [opt-in system callback subclass](platforms.md#android-system-requests). Give `--serial emulator-5554` if several devices are attached. Linux targets the device's primary ABI. Native execution on an x86-64 emulator needs the Linux [patched translator](platforms.md#optional-android-llvm-experiment): pass `--llvm /path/to/rattle-arm64` or install it as `build/arm64/llvm/rattle-arm64` in the SDK checkout. The Windows kit builds only ARM64 APKs. An x86-64 emulator must explicitly advertise `arm64-v8a`; `run` labels this as translated execution.

For an offline build without a device:

```sh
rattle build apk
rattle build apk --release
```

The default ABI is `arm64-v8a`. On an x86-64 emulator, the installed kit requires an image that advertises `arm64-v8a` via its native bridge. `rattle run android` reports translation explicitly. For a native x86-64 APK, use the [Linux LLVM path](platforms.md#optional-android-llvm-experiment) with `--abi x86_64`. Both `build` and `run` accept `--vulkan` and `--images images/`. See [renderer and text requirements](platforms.md#nativeactivity-without-application-dex) before opting into `--native-text`. The image directory is packaged in full.

`rattle.toml` sets `name`, `package`, `version_code` and `version_name`. Replace `com.example.my_app` with your own application ID before distribution. Increase the integer version code with each release. The debug ID adds `.debug` so test data and the SDK's disposable debug key stay separate from release installs.

- `build/my-app-arm64-v8a-debug.apk` is signed for development.
- `build/my-app-arm64-v8a-release-unsigned.apk` is aligned but **not installable** until signed. `--release` never selects the debug key. Release builds optimize the model together with the host. Debug builds optimize the host separately and skip model optimization for shorter rebuilds. Measure runtime performance with release builds.
- To produce `build/my-app-arm64-v8a-release.apk`, use your own keystore outside the project. Supply `RATTLE_STORE_PASSWORD` through the environment and, if different, `RATTLE_KEY_PASSWORD`. Do not put passwords in `rattle.toml`, shell history or source control.

```sh
rattle build apk --release --keystore /secure/path/upload.p12 --alias upload
```

The builder verifies signed APKs, checks 16 KiB alignment and prints a SHA-256 digest. Failed builds leave any previous APK intact. [Run the host-side packaging test](../ports/android/tests/cli.py) with `./ports/android/tests/cli.py` from the checkout; it creates a temporary project and test key without using a device.

### Test the app model without Android

The development kit's [reading starter](../examples/reading.rt) includes [test.rt](../examples/reading_test.rt). On Linux x86-64, install `qemu-aarch64-static` (for example, the `qemu-user-static` package) alongside bubblewrap. From the app directory:

```sh
rattle check
rattle test
```

`check` type-checks the application and, when present, the separate `test.rt` root without running either. `test` compiles `test.rt` as a separate ARM64 Linux executable with access to `app`, `ui`, `std` and `core`. Give it a `fn main()` and use ordinary Rattle assertions. An absent test file, compile error, failed assertion, timeout or nonzero exit fails the command. Execution runs in a fresh bubblewrap environment without the project, network or device. There is no APK, signing key, JDK or Android SDK requirement. This runner is Linux-only. It tests the model with the Linux standard library, not the [Android runtime](platforms.md#android-standard-library).

Use [`ui::testing`](../sdk/ui/src/testing.rt) to build a full frame, inspect active control messages, check the requested commands and exercise actual task code. See the [Forma tests](../examples/forma/test.rt) for ledger invariants and damaged imports and [Atlas tests](../examples/atlas/test.rt) for cancellation and rejected results. These tests do not simulate OS permission dialogs, render pixels, run SQLite or contact services. Test those paths on Android too.

### Rebuilding an app

Run `rattle build apk --watch` for a signed debug APK after each save, or `rattle run android --watch` to install and relaunch it as well. Save a source file in the project tree, `rattle.toml` or a file in the `--images` directory. A compilation error leaves the last good APK in place. Stop with Ctrl-C. Restart the command after changing the SDK, toolchain or external inputs. Watch uses Linux inotify or Windows directory change notifications; it does not install a service.

`--watch` replaces the APK and starts a new process when installing. Only state your app persists survives. A foreground JDK 17+ helper uses Android Build Tools' `apksig` to sign and verify debug APKs with APK Signature Scheme v2 (minimum API 26). It reads the local debug key, never the release key. It runs on the build machine, not in the app. The builder reuses the `zipalign` check only when all entry names, compression methods and data offsets match a checked layout. The portable SDK prepares hash-checked Python bytecode for its own build tools alongside the signer setup. Release signing still uses `apksigner` directly.

`run android` and `build apk` can reuse a successful frontend result when the entire private source snapshot (including paths), compiler identity, options, dependency interfaces and layouts match. Adding or removing a module invalidates the entry even if `main.rt` did not change. A missing or damaged output forces recompilation. A watch session instead retains compiler state across edits. In debug builds the model and renderer are separate objects in the same library. The builder caches Clang objects by preprocessed input and reuses unchanged GLES or Vulkan resources. A one-shot debug build can reuse the last verified signed APK when the full unsigned ZIP, key, signer and tool identities match and the cached bytes pass their digest check. It never takes a signature from the project directory. Alignment is checked on every build. Use `--no-cache` to force a fresh signature; release signatures are never reused.

Use `--no-cache` to bypass mutable object caches, not the installed runtime. The kit includes checked UI interfaces, layouts and bodies, ARM64 hosts for GLES and Vulkan, and precompiled Vulkan shaders. A damaged host fails validation; reinstall the kit. Source checkouts build these components locally. The SDK's private `build/android/objects/` directory contains compiled code from the last build of each configuration. Remove it between builds to clear the cache. The packaged debug signer shares HotSpot class metadata between invocations (`signer.jsa` and `signer.key` in `build/android/`), not application objects. Keep the SDK user-writable and private: checksums detect accidental corruption, not malicious changes to your tools.

### Hot reload on Android

From a source checkout, rebuild the cross tools once with `./ports/arm64/setup.sh`. In a standalone project, run:

```sh
rattle run android --hot
```

This installs a **separate, debuggable** `<package>.debug.hot` APK. Keep the app in the foreground, change the view or an event handler in any application module and save. The builder sends a native model library over authorized ADB using `run-as`, not a new APK. A successful update replaces the model in the same process; the renderer and GPU resources stay alive. The terminal reports acceptance by the app, not presentation of a frame. Ctrl-C ends the build session. The update is in memory: a new process loads the model from the installed APK. Restart the command after a device or process restart, or to change the manifest, assets, toolchain or SDK.

The old model calls `Application::save`; the replacement must accept the same `VERSION` and consume the entire snapshot in `restore`. Save everything you want to keep. In-memory layout may change; pointers and queued jobs do not migrate. A compiler error, incompatible snapshot or rejected initial view leaves the old model active. The app can reject a reload during input, background work or an inactive window. Finish the interaction and save again. A lost ADB acknowledgement means the outcome is unknown.

The first update sends a full library. For subsequent models up to 4 MiB, the builder sends a compressed byte difference against the last acknowledged library when smaller. The device reconstructs a **new** file, checking the base and output CRC32 before loading it. These checks detect accidental corruption, not malicious code. An explicit base mismatch triggers a full transfer. A lost reply discards the builder's reference; it does not automatically repeat an update. `RATTLE_BUILD_STATS=1` reports the module and payload sizes before ADB framing or Windows base64 encoding.

The resident direct compiler keeps up to four successful model objects of at most 2 MiB each. Undo and redo can skip type checking and emission when all source paths, contents and the compilation mode match in the same fixed SDK session. New edits still use the incremental compiler. The final linker and device checks still apply to an object cache hit.

For a same-size edit to a literal, such as changing `Reset` to `Clear`, the direct ARM64 loader can keep the existing code and pass a new read-only constant table to the model. This requires an immutable module and a byte-for-byte match outside the table and the linker build ID. The app still validates the configuration, restores the snapshot and checks the view before switching. `RATTLE_BUILD_STATS=1` reports `reused loaded code` when this succeeds. Other edits use the normal module loader.

Use the emulator's native ABI for long sessions. When running ARM64 code through an x86-64 Android native bridge, the translator can retain generated code after unload. The host reuses up to 16 previous immutable libraries (8 MiB of file contents total) for exact undo/redo on that bridge. This does not bound translator memory for a stream of unique modules. A normal native session retains no such history.

Use only trusted code on a development device. The module runs inside the app with its permissions; a native crash or side effect cannot be rolled back. Android must permit `run-as` and loading a read-only library from private app storage. No network listener, release signing or release loader is involved. The [device test](../ports/android/tests/reload.py) changes both the state layout and button behavior, checks the slider pixels and PID, and exercises rejected edits.

Both `--watch` and `--hot` keep a compiler session and native platform objects until exit. Direct ARM64 generation reuses matching function bodies and resolves branches and data addresses again. Edits confined to instructions and constants that do not affect placement or relocations can reuse the last LLD layout. A change to section sizes, symbols, relocation sites or writable data forces a fresh link. The first update after installation also needs a fresh link: its library does not contain the renderer.

Release, `--native-text` and [LLVM](platforms.md#optional-android-llvm-experiment) builds always use the system linker. Rebuild the optional translator with the current patch before using watch mode. The resident translator retains decoded SDK inputs, rebuilds the call graph and skips Clang for unchanged debug modules. Hot reload compares incoming code with the last accepted module before loading another copy. Set `RATTLE_BUILD_STATS=1` to see query counts, function reuse and `reused LLD layout` on eligible updates. `--no-cache` bypasses the resident compiler and mutable object caches.

### Move the Android SDK to another machine

After the [source setup](#build-from-source) and `./ports/arm64/setup.sh`, run the following in a trusted checkout with JDK 17+, Android platform 36, Build Tools 36.0.0 and NDK 28.2.13676358 installed. Packaging builds the signing helper, callback DEX, Android hosts and shaders once. It uses the local bootstrap notices or the pinned SDK archive already downloaded by setup. It never includes a keystore or user project.

```sh
./ports/android/package.sh
cd build/android/package
sha256sum -c SHA256SUMS
```

Transfer the archive, `install-android.py` and `SHA256SUMS` to a compatible Linux x86-64 host. Authenticate the installer and checksums through a trusted channel. The archive digest embedded in the installer protects against a mismatched download, not a malicious installer. In the directory with those files:

```sh
sha256sum --ignore-missing -c SHA256SUMS
python3 -ISB install-android.py --offline
export PATH="$HOME/.local/bin:$PATH"
rattle --version
rattle doctor
```

The installer checks the archive against its embedded digest, type-checks a starter without Android tools, then selects the kit via `~/.local/lib/rattle/current`. Set `RATTLE_PREFIX` to an absolute prefix to install elsewhere. A repeat install preserves the same kit's key and caches. New versions use a separate directory and debug identity. Android will not update an APK signed with a different key; back up app data before uninstalling. To remove the kit, remove the managed `bin/rattle` link and its `lib/rattle` directory only after preserving any needed keys. The installer never modifies shell profiles, `rattle-lsp` or an unrelated command.

The installer needs Python 3.11+ and, on Linux, bubblewrap with user namespaces enabled. It uses the adjacent archive first. Without `--offline` or an explicit archive path it can also fetch the pinned archive from the `android-v<version>` GitHub release. The [rc.7 release](https://github.com/oxura/rattle-core/releases/tag/android-v0.2.0-rc.7) includes both archives and a single installer.

For one-step setup, run `python3 -ISB install-android.py --setup` on Linux or `py -3 -ISB install-android.py --setup` on Windows. This also runs `doctor --install-android` before switching the active version. Install Java and the Android command-line tools first. `--offline` skips setup entirely. Neither option edits your shell profile.

The kit includes the Rattle frontend and ARM64 cross-linker, UI sources and checked library, prebuilt Android hosts, four templates and the semantic server. It does not include Android Studio, the SDK/NDK toolchains, a JDK, signing keys, optional native text libraries, the x86-64 LLVM translator or proof inputs. Run `ports/android/tests/release.sh` after packaging to check installation, NDK-free and extended builds, signatures and failure paths. The prebuilt hosts are for Rattle applications, not arbitrary C imports. Use the source checkout and NDK for native extensions.

### Windows x64 Android kit

Use 64-bit Python 3.11+ on x64 Windows with AVX2. No WSL, administrator privileges or source checkout are required. Obtain `install-android.py`, `rattle-android-sdk-0.2.0-rc.7-windows-x86_64.zip` and authenticated `SHA256SUMS`. Compare both hashes before executing the installer. In PowerShell:

```powershell
Get-FileHash -Algorithm SHA256 install-android.py, rattle-android-sdk-0.2.0-rc.7-windows-x86_64.zip
py -3 -ISB install-android.py --offline
$env:Path = "$env:LOCALAPPDATA\Rattle\bin;$env:Path"
rattle new trail --template pulse
cd trail
rattle check
rattle doctor --install-android
rattle build apk
rattle run android --hot
```

The installer verifies the ZIP, checks a starter and selects a versioned installation via `rattle.cmd`. It does not edit the system PATH. Use `python` instead of `py -3` if Python is on PATH without the launcher. Set `RATTLE_PREFIX` before installation to choose a different absolute location; add its `bin` directory to PATH. Prefer short ASCII paths for the kit, JDK and Google tools: some Android tools still use narrow paths. The app directory can contain spaces and Unicode. Set `JAVA_HOME` to a JDK 17+ and `ANDROID_HOME` to the Android SDK (default `%LOCALAPPDATA%\Android\Sdk`). Install the Android command-line tools before using `--install-android`. Use an authorized ARM64 Android device, API 26 or newer.

**Trusted projects only.** The [native Windows host](platforms.md#windows-android-host) does not isolate the compiler or provide the Linux proof host. `rattle lsp` runs on stdio in the project directory. If an editor cannot execute `.cmd` files directly, use `cmd.exe /d /c rattle lsp`. The optional Linux LLVM and native text paths are not in this kit.

Maintainers build both archives from a Linux checkout. Install `gcc-mingw-w64-x86-64-posix` (Ubuntu) or another x64 MinGW-w64 GCC with GNU ld, then use the source prerequisites above:

```sh
./ports/arm64/setup.sh --windows
python3 -ISB ports/windows/link.py
./ports/android/package.sh --windows
(cd build/android/package && sha256sum -c SHA256SUMS)
```

Run `python -ISB ports/windows/test_sdk.py build/android/package` on Windows with the Android packages installed. The CI job transfers only the matching installer, ZIP and test script to a Windows runner; the upstream source tree need not be representable on NTFS.

## Build the SDK locally

In a **clean checkout**, use trusted Rattle and AnTT executables from the same revision instead of the downloads. To obtain them without a prebuilt Rattle compiler, follow the [upstream bootstrap](../language/rattle/README.md#building-from-source). It requires rustup, network access, substantial memory and several hours. From the repository root:

```sh
(cd language/antt && rustup target add x86_64-unknown-linux-musl)
(cd language/rattle && ./bootstrap.sh)
./lsp/setup.sh --local language/rattle/build/rattle language/rattle/build/cargo/release/antt
./lsp/dev.py build
./lsp/dev.py diagnostics --workspace lsp
```

The `--local` step itself works offline. It builds the seven standard library crates from `language/rattle/library/` in a sandbox, using upstream dependency order and optimized objects. It refuses to replace an existing SDK. This does not bootstrap the compiler again or prove the libraries. The proof host still requires the pinned compiler and proof environment. A different compiler build is not automatically trusted for verification.

## Optional proof inputs

Only install these for [formal checks](verification.md). Budget several GiB of additional disk space, including temporary extraction. The proof installation also uses GNU findutils, sed, awk and the system's standard `/usr` layout.

For the **installed release**, run `rattle-lsp setup-proof`. This downloads the SDK, upstream source archive and checked libraries to temporary storage, verifies them and stores the compiler alongside the checked inputs. It does not change your installation. The standalone `antt` executable is not required for this path.

For a **source build**, reuse its SDK and the logic sources under `language/`. Setup still needs the pinned checked libraries:

```sh
./lsp/setup-proof.sh
python3 examples/warehouse/demo.py --verify
```

The default location is `${XDG_CACHE_HOME:-$HOME/.cache}/rattle-lsp/proof-3237c14`. Set `RATTLE_PROOF_DIR` to a private absolute path for **both** setup and subsequent invocations to override it. A repeat setup validates the existing tree. A missing or mismatched environment is not a successful proof. Start a new server after changing the installation.

With the build toolchain already installed, `./lsp/setup-proof.sh /path/to/checked.tar.gz` prepares a checkout offline. To use the exact upstream source archive instead of the in-tree logic, pass `source.tar.gz` before `checked.tar.gz`. The same hashes apply offline.

### Build proof inputs locally

After the [compiler and SDK build](#build-the-sdk-locally), use the version of Bazel specified by [Rattle](../language/rattle/.bazelversion). Bazel may need the network to fetch its dependencies. From the repository root:

```sh
(cd language/rattle && bazel build --define checked=off //bazel:checked_linux_logic //library/std)
export RATTLE_PROOF_DIR="$PWD/lsp/.toolchain/local-proof"
./lsp/setup-proof.sh --local language/rattle/bazel-bin
python3 examples/warehouse/demo.py --verify
```

`checked=off` disables reuse of prechecked release results, not checking. The local installer needs a **new** proof directory. It copies the compiler, Linux logic, contracts and theorems without downloading anything and checks the same compiler, SDK and environment digests as the archive installer. A mismatch blocks installation; building a different compiler does not authorize a new proof environment.

Keep `RATTLE_PROOF_DIR` set when launching either the checkout or the installed server. The installed server can use this directory offline, without the checkout or Bazel. Run `rattle-lsp setup-proof` with that variable set to validate it.

## Supply chain

All components target [anthropics/rattle at 3237c1496bb7566637d2bacf51c67d8c984d4e56](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). There is no compatibility promise for other revisions. Upstream publishes source. The two binary distributors below are independent third parties.

| Input | Purpose | Source |
| --- | --- | --- |
| `source.tar.gz` | Logic sources for the installed server's optional proof setup | [Pinned GitHub archive](https://codeload.github.com/anthropics/rattle/tar.gz/3237c1496bb7566637d2bacf51c67d8c984d4e56) |
| `sdk.tar.gz` | Compiler, compiled standard library and notices | [oh-meh, 3237c14-1](https://github.com/oh-meh/rattle-unofficial-build/releases/tag/3237c14-1) |
| `antt.tar.gz` | AnTT for ABI table generation during a source build | [suryarajendhran, rattle-3237c1496](https://github.com/suryarajendhran/rattle-builds/releases/tag/rattle-3237c1496) |
| `checked.tar.gz` | Optional checked Linux logic and standard library proofs | [Same release](https://github.com/suryarajendhran/rattle-builds/releases/tag/rattle-3237c1496) |

[Input pins](../lsp/tools/inputs.sh) and [setup](../lsp/setup.sh) check SHA-256 **before extraction**. A digest identifies bytes; it does not authenticate a builder or establish soundness. A regenerated archive, even for the same Git revision, can fail this check. Investigate the source rather than replacing the hash.

## Rebuild the release

From a fresh checkout, run `./lsp/setup.sh`, `./lsp/dev.py build` and `bash lsp/tools/package.sh` to package from the pinned SDK archive. For the original v0.1.0 layout, follow the [tagged instructions](https://github.com/oxura/rattle-core/blob/v0.1.0/docs/installation.md).

Alternatively, after building the local SDK and server, generate the license bundle with the Rust toolchain used for the bootstrap. This requires Rust's documentation component and network access for any missing crate sources. The packaging step itself is offline:

```sh
(cd language/antt && rustup component add rust-docs)
./language/rattle/bootstrap/notices.sh
bash lsp/tools/package.sh --local
```

Both paths require the same normalized digest of all fourteen SDK interfaces and layouts plus the complete notice bundle. The installer, archive and `SHA256SUMS` go to `dist/`. Compare `SHA256SUMS` across builds. Matching packages do not establish that the compiler was independently bootstrapped.

## Redistribution

Rattle Core is [Apache-2.0](../LICENSE). See [NOTICE](../NOTICE) for upstream attribution, including the license of the adapted proof fixture in `lsp/tests/verification.py`. The [upstream notice](../language/NOTICE) lists component notices for Rattle, AnTT and the x86 model. Keep the relevant license texts and notices with linked binaries and SDK files. The SDK archive contains `rattle/notices/`; do not redistribute a bare build executable without its notices.
