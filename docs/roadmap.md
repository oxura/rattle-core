# Roadmap

Build one Rattle distribution for writing, analyzing, verifying and shipping applications. Keep a single language frontend and standard library across the compiler, editor and agent tools. Users who only need the language server should not have to install a compiler, a proof environment or a mobile SDK.

This is a development plan, not a list of supported targets. See [platforms](platforms.md) for what runs today and [verification](verification.md) for what a verdict establishes.

## 0. Bring the compiler and server into one repository

**Start with a compatibility baseline on Linux x86-64.** From a clean checkout, record the toolchain identities, build the server, run self-analysis and the [integration suites](../CONTRIBUTING.md), and replay the [warehouse investigation](warehouse.md) with and without proofs. Include `exprc` and `zlib/common` from the matching Rattle tree. Record cold and warm latency and peak memory so later changes have a reference point.

1. Import [the pinned upstream revision](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) once under `language/`, preserving history, licenses, notices, symlinks and the relative layout of Rattle, AnTT and the x86 model. Keep the import separate from local patches.
2. Move the server and its tests under `lsp/` in a separate change. Build against the in-tree compiler sources and matching SDK. Keep published installation paths, protocols and client ownership of writes intact.
3. Repeat the baseline from a clean checkout. Compare diagnostics, symbol resolution, edit plans and proof outcomes, not just exit codes. Explain any differences before integrating platform patches.

The first milestone is the same working server backed by local compiler sources. No language changes, new agent tools or platform backends belong in the migration.

## 1. Build the toolchain from source

Bootstrap AnTT and Rattle, rebuild the SDK and proof inputs, and compare the final compiler stages byte for byte. Record source revisions, build commands and artifact checksums. Rebuild and test the server without depending on a third-party Rattle binary. Matching compiler stages establish reproducibility of that step, not semantic correctness.

Keep the base server, developer toolchain, proof environment and target SDKs separately installable. Reject incompatible combinations rather than silently substituting a different compiler or reusing stale proof results.

## 2. Test the riskiest assumptions in parallel

Once the baseline is stable, run small experiments against the same compiler revision. They need not wait for a complete distribution. The linked projects are candidates to evaluate, not shipped dependencies.

| Experiment | Evidence needed before integration |
| --- | --- |
| Compiler API | Use compiler results directly for a real editor recovery or invalidation case. Measure correctness, latency and memory against the baseline. |
| Linux ARM64 and Apple Silicon | Compare [native ARM64](https://github.com/xymoxy/rattle) with the [LLVM approach](https://github.com/roscopeco/rattle/tree/macos-arm64/port-macos) on the same programs. Check ABI, runtime behavior and failures on hardware. Test hosting the compiler separately from running its output. |
| Android | Produce an `arm64-v8a` shared library with a narrow C ABI. Use the [scalar object experiment](https://github.com/anthropics/rattle/pull/228) as a reference. Link with the NDK, call through JNI and install an APK on a physical device. A Linux executable is not an Android library. |
| WebAssembly | Evaluate [rattle-wasm](https://github.com/mikamika06/rattle-wasm) against the original interpreter. Run the same application logic in a browser and identify unsupported operations before deployment. |
| Rattle UI | Reproduce [RPUI](https://github.com/avias8/rpui) screenshot tests, then run an interactive Linux window. Separate layout, input and drawing from platform services before adding another renderer. |

For each candidate, pin a commit, review the diff and licenses (including assets), reproduce the author's tests and add negative cases. Preserve attribution and integrate only the parts that pass. Do not merge entire competing forks or maintain separate implementations of language semantics.

The [warehouse desktop experiment](warehouse.md#run-the-interactive-example) exercises the RPUI renderer with a separate SDL3 window adapter. It is an opt-in source build, not part of the language server package.

The [ARM64 experiment](platforms.md#experimental-arm64-builds) cross-builds the warehouse logic, headless renderer and server. It also tests an ARM64-hosted compiler subset against the cross-build. QEMU covers Linux user mode; Apple Silicon execution, real hardware and a full toolchain bootstrap are separate gates.

The [Android experiment](platforms.md#android-apps-experimental) separates Rattle application code from the reusable Android platform host. Measure release-mode interaction latency and frame deadlines on the same physical device before comparing native and ART execution. A cross-build or an emulator run is not hardware evidence.

## 3. Unify project builds

Give the compiler, LSP, CLI and MCP the same project roots, dependency graph, target settings and SDK identity. Make creating, running, testing, verifying and packaging an application possible without hand-editing compiler build rules. Measure incremental builds against clean builds and compare their outputs before reusing more work.

## 4. Ship one application across desktop, Android and the web

Use the warehouse as the acceptance test. Start with native Android controls and a thin JNI bridge. The shipping calculation must run in Rattle, not in the host. With eight units held and ten shipped, dispatching three must leave five held and thirteen shipped. Reject excessive quantities and overflow without changing stock. Reintroduce the original bug and check that the same contracts catch it.

Then share the Rattle view and application logic across Linux, Android and the browser. Prioritize Unicode text, input methods, focus, touch, accessibility and lifecycle handling. Keep the CPU renderer as a visual reference. Profile scrolling, animation and text input on real devices before choosing a GPU backend. Track frame times and missed frames rather than promising a refresh rate.

## 5. Expand native support and proof coverage

Evaluate Windows x64, macOS Intel and iOS, including the [Darwin model and Apple port](https://github.com/anthropics/rattle/pull/3). Report compiler host, application target, server isolation and proof coverage separately. Label emulation and remote execution explicitly.

A proof about a Rattle function at the MIR level does not verify a new code generator, JNI bridge, renderer or operating system. Require independent evidence for each additional claim. Preserve the original contracts and report unresolved obligations and trust assumptions.

## 6. Make releases usable from a clean machine

Provide a versioned installer with checksums, compatibility checks and optional target components. Test installation, upgrades, relocation and rollback. The end-to-end release test is a fresh user creating, editing, testing, verifying and packaging the warehouse application for a supported target using the documented commands.

## Android milestone 32: production readiness

Use the [Forma workload](platforms.md#forma) alongside isolated measurements. These are engineering goals, not benchmark results. The first two workstreams cover the existing compiler and rendering paths.

| Workstream | Scope and acceptance criteria |
| --- | --- |
| 32.1 ARM64 | Improve register lifetimes, temporary storage, loops, collections and cross-module code. Keep checks unless their preconditions are established. Compare behavior and emitted code with independent backends. |
| 32.2 GPU and power | Reduce overdraw, transfers, repeated text layout and effects work. Respect display timing, stop idle work, check both renderers against pixels and measure energy only on devices with suitable counters. |
| 32.3 UI authoring | Simplify component composition, motion, typography and accessible controls. Measure steady-state allocation and rendering cost. |
| 32.4 Edit cycle | Shorten checked rebuilds, linking, signing and hot updates without reusing stale code or losing state. Investigate sub-8 ms signed edits and sub-12 ms reloads on Level, and sub-50 ms reloads on Forma. |
| 32.5 Application SDK | Unify state, navigation, storage, networking, media, device, task, localization and testing APIs around demonstrated app needs. |
| 32.6 Forma | Extend the ledger with full records, paged SQLite, budgets, currencies, import/export and additional invariants. Test 100,000 and one million records without materializing the history. |
| 32.7 Agent workflow | Connect semantic exploration, edits, tests, device interaction and verification using existing interfaces first. Keep writes under client control. |
| 32.8 Comparisons | Compare equivalent workloads across Android toolkits, including sustained runs on multiple hardware tiers. Report the protocol, sample counts and limitations alongside results. |
| 32.9 Distribution | Validate clean installs, upgrades, rollback, SDK discovery, release signing and app bundles. Exercise the documented workflow from Linux and Windows. |
