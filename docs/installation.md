# Installation and compatibility

## Build from source

Use a trusted checkout on **Linux x86-64 with AVX2**, a recent kernel with user namespaces, `memfd_create` and `pidfd_open`, Python 3.11 or later (standard library only), bubblewrap, Bash, curl, Git, GNU tar, gzip and GNU coreutils. These commands target Ubuntu 24.04:

```sh
sudo apt-get update
sudo apt-get install -y git curl ca-certificates python3 bubblewrap
git clone https://github.com/oxura/rattle-lsp.git
cd rattle-lsp
./setup.sh
./dev.py build
./dev.py diagnostics --workspace .
```

Setup checks the CPU, Python and sandbox before downloading. **Ubuntu 24.04 can deny bubblewrap access to user namespaces even after installation.** Test with `bwrap --unshare-all --ro-bind / / -- /bin/true`. A loopback or namespace permission error requires an administrator-approved policy or another host. Restricted containers often lack this capability too.

The [CI job](../.github/workflows/ci.yml) loads a temporary AppArmor profile for `/usr/bin/bwrap` only on a disposable runner that needs it. That grants the capability to anyone running that executable, not just this project. Do not copy this policy onto a shared host without review. Neither setup script changes host policy. Do not run the server as root or turn off sandboxing.

Run the launcher, **not** `build/rattle-lsp` directly. The latter expects paths and a project descriptor supplied by the launcher. For example:

```sh
./dev.py --stdio --workspace examples/warehouse
```

This waits for an LSP client. Use `diagnostics` instead for an immediate JSON result. See [LSP](lsp.md), [CLI and MCP](agents.md) and [project selection](architecture.md).

Build inputs live in `.toolchain/`, outputs in `build/`. Use a clean checkout for a release or a toolchain change. Repeating `./dev.py build` in a trusted checkout can reuse compiler interfaces. No Bazel, Rust, AnTT installation or Python packages are needed. Building rattle-lsp uses the **unproved** upstream build mode.

## Optional proof inputs

Only install these for [formal checks](verification.md). Budget several GiB of additional disk space, including temporary extraction. The proof installation also uses GNU findutils, sed, awk and the system's standard `/usr` layout.

```sh
./setup-proof.sh
python3 examples/warehouse/demo.py --verify
```

The default location is `${XDG_CACHE_HOME:-$HOME/.cache}/rattle-lsp/proof-3237c14`. Set `RATTLE_PROOF_DIR` to a private absolute path for **both** setup and subsequent invocations to override it. A repeat setup validates the existing tree. A missing or mismatched environment is not a successful proof. Start a new server after changing the installation.

With the build toolchain already installed, `./setup-proof.sh source.tar.gz checked.tar.gz` accepts local archives. The first is the pinned source archive (`.toolchain/source.tar.gz` after setup); the second is the `checked.tar.gz` asset below. The same hashes apply offline.

## Supply chain

All components target [anthropics/rattle at 3237c1496bb7566637d2bacf51c67d8c984d4e56](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). There is no compatibility promise for other revisions. Upstream publishes source. The two binary distributors below are independent third parties.

| Input | Purpose | Source |
| --- | --- | --- |
| `source.tar.gz` | Original compiler crates, AnTT library and proof logic | [Pinned GitHub archive](https://codeload.github.com/anthropics/rattle/tar.gz/3237c1496bb7566637d2bacf51c67d8c984d4e56) |
| `sdk.tar.gz` | Compiler, compiled standard library and notices | [oh-meh, 3237c14-1](https://github.com/oh-meh/rattle-unofficial-build/releases/tag/3237c14-1) |
| `antt.tar.gz` | AnTT for ABI table generation during a source build | [suryarajendhran, rattle-3237c1496](https://github.com/suryarajendhran/rattle-builds/releases/tag/rattle-3237c1496) |
| `checked.tar.gz` | Optional checked Linux logic and standard library proofs | [Same release](https://github.com/suryarajendhran/rattle-builds/releases/tag/rattle-3237c1496) |

[Input pins](../tools/inputs.sh) and [setup](../setup.sh) check SHA-256 **before extraction**. A digest identifies bytes; it does not authenticate a builder or establish soundness. A regenerated archive, even for the same Git revision, can fail this check. Investigate the source rather than replacing the hash. For an independent bootstrap, see [upstream instructions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#building-from-source).

## Redistribution

rattle-lsp is [Apache-2.0](../LICENSE). See [NOTICE](../NOTICE) for upstream attribution, including the license of the adapted proof fixture in `tests/verification.py`. The upstream [Rattle notice](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/NOTICE) and [AnTT notice](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/NOTICE.md) identify third-party licenses. Keep the relevant license texts and notices with linked binaries and SDK files. The SDK archive contains `rattle/notices/`; do not redistribute a bare build executable without its notices.
