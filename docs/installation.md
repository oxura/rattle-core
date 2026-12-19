# Installation and compatibility

## Install a release

On [supported Linux hosts](platforms.md), the base release requires Python 3.11+, bubblewrap with working user namespaces, Bash, curl, gzip, GNU tar and standard GNU utilities (`sha256sum`, `env`, `diff` and `mv`). No package manager, Python dependencies or compiler binaries are installed by the script. See the Ubuntu namespace note below before installing on a restricted host.

```sh
curl -fsSL https://github.com/oxura/rattle-lsp/releases/download/v0.1.0/install.sh | bash
export PATH="$HOME/.local/bin:$PATH"
rattle-lsp --version
```

By default, the installer creates `~/.local/lib/rattle-lsp/0.1.0/` and a relative symlink at `~/.local/bin/rattle-lsp`. Set `RATTLE_LSP_PREFIX` to an absolute directory in your environment to change the prefix. No privileged installation, shell profile edits or background service. Move the whole prefix or run the archive's `rattle-lsp` launcher in its extracted directory. To uninstall, remove the link if it still points to this version, then remove that version's directory. The optional proof cache is separate.

### Inspect and install offline

Running an installer fetched over HTTPS trusts that release and its publisher. For a manual installation, download the three files from [v0.1.0](https://github.com/oxura/rattle-lsp/releases/tag/v0.1.0) into a new directory. Inspect `install.sh` before running it:

```sh
sha256sum -c SHA256SUMS
bash install.sh rattle-lsp-0.1.0-linux-x86_64.tar.gz
```

The release installer contains the SHA-256 of the archive. It checks the digest, extracts to a temporary directory and checks a small project before linking the command. It refuses a conflicting command or a different installation at the same path. Checksums downloaded from the same release are **not** independent signatures.

The base archive includes the server, launcher, proof host, upstream notices and fourteen `.rti`/`.rtc` interface and layout files. It omits `rattle`, `antt`, code generation objects, compiler sources and checked proof libraries. The source checkout's special self-analysis target needs compiler interfaces from a local build; use the checkout launcher for that target.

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

For the **installed release**, run `rattle-lsp setup-proof`. This downloads the SDK, upstream source archive and checked libraries to temporary storage, verifies them and stores the compiler alongside the checked inputs. It does not change your installation. The standalone `antt` executable is not required for this path.

For a **source build**, reuse its SDK:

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

## Rebuild the release

Start from the matching tag in a fresh directory. Run `./setup.sh`, `./dev.py build` and `bash tools/package.sh`. The three outputs go to `dist/`. Packaging reads the interfaces and notices directly from the checksum-pinned SDK and normalizes archive order, timestamps, ownership, permissions and the gzip header. Compare `SHA256SUMS` across independent builds. This procedure does not reproduce the third-party compiler bootstrap.

## Redistribution

rattle-lsp is [Apache-2.0](../LICENSE). See [NOTICE](../NOTICE) for upstream attribution, including the license of the adapted proof fixture in `tests/verification.py`. The upstream [Rattle notice](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/NOTICE) and [AnTT notice](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/NOTICE.md) identify third-party licenses. Keep the relevant license texts and notices with linked binaries and SDK files. The SDK archive contains `rattle/notices/`; do not redistribute a bare build executable without its notices.
