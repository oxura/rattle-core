# Contributing

Start with the [build instructions](docs/installation.md) and [architecture](docs/architecture.md). Before proposing a new public tool, describe the task that cannot be expressed through the current [agent interface](docs/agents.md).

## Reporting a bug

Include the client and protocol, Linux distribution, Python and bubblewrap versions, project layout, the smallest reproducer you can share, and the expected and actual results. For stale data, specify disk versus unsaved text and the order of requests. Remove private paths, code and credentials. Use the [security policy](SECURITY.md) for vulnerabilities.

## Preparing a patch

Keep semantic decisions in Rattle. Prefer upstream compiler facts over spelling matches; label missing evidence rather than implying a negative result. Keep the Python launcher and proof host limited to integration and isolation. A change to snapshot identity, diagnostics, edit preconditions or verification must describe what it invalidates.

From the repository root, rebuild and run the affected suites. The base integration checks use no proof cache:

```sh
./lsp/dev.py build
for project in lsp language/rattle/examples/{exprc,zlib/common}; do
  ./lsp/dev.py diagnostics --workspace "$project"
done
for suite in stdio project intellisense agents changes client; do
  python3 "lsp/tests/$suite.py" ./lsp/dev.py || exit 1
done
python3 examples/warehouse/demo.py
```

For Android changes, [prepare the host](docs/installation.md#create-an-android-app) and rebuild `./ports/arm64/setup.sh` after changing the emitter. Run `./ports/android/tests/cli.py`, then `./ports/android/package.sh` and `./ports/android/tests/release.sh` for distribution changes. The worker, rendering and SQLite probes in `ports/android/tests/` use `qemu-aarch64-static`. Label [device measurements](docs/platforms.md#compare-android-runtimes) by ABI, native bridge, renderer and refresh period. Never use a personal device for tests that clear data or uninstall packages.

For changes to verification, edit plans or proof inputs, also run:

```sh
./lsp/setup-proof.sh
python3 lsp/tests/verification.py ./lsp/dev.py
python3 lsp/tests/edit.py ./lsp/dev.py
python3 examples/warehouse/demo.py --verify
```

`lsp/tests/proof_pair.sh` exercises the compiler outside the server against two bodies and an unchanged contract. It prepares a separate temporary proof environment. These checks use real upstream executables, not simulated verdicts.

Keep the [imported tree](language/) separate from server changes. Preserve its symlinks, file modes, byte content and license notices when importing a revision. Make local compiler changes in separate commits and follow the [upstream build instructions](language/rattle/README.md#building-from-source). A different compiler or SDK requires a new compatibility review before it can be used for proofs.

Use a focused regression case for a user-visible bug. Include negative cases, commands and results in the pull request. Update affected examples and public documentation. Do not submit toolchain files, caches, generated binaries, proof inputs or private logs.

By contributing, you agree that your contribution is licensed under [Apache-2.0](LICENSE). Preserve third-party notices and identify the source and any modifications when adapting existing code.
