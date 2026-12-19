# Platforms and remote use

The release runs on **x86-64 Linux with AVX2**. Use an x86-64-v3 CPU, a kernel with working user namespaces, `memfd_create` and `pidfd_open`, and [bubblewrap](installation.md). The installer checks architecture and AVX2, creates a sandbox and type-checks a small program. This is a compatibility probe, not a test of every instruction or proof assumption.

| Client machine | Where the server can run |
| --- | --- |
| Linux x86-64 | Locally with the required CPU and sandbox support. |
| Windows x64 | A suitable [WSL 2](https://learn.microsoft.com/en-us/windows/wsl/compare-versions) distribution or an SSH host. WSL 1 and native Windows are not targets. Keep the project and cache on the Linux filesystem. |
| macOS Intel | An x86-64 Linux VM exposing AVX2, or an SSH host. No Mach-O executable. |
| macOS Apple Silicon | An x86-64 Linux SSH host. [Intel translation in ARM Linux VMs](https://developer.apple.com/documentation/Virtualization/running-intel-binaries-in-linux-vms) is not a native port; the Linux guest, CPU flags and sandbox are separate requirements. |
| Linux ARM64 | An x86-64 Linux SSH host. A full x86-64 guest would require CPU emulation, not just an `amd64` container image. |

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

## WebAssembly

There is no upstream Wasm backend or matching SDK. [WASI](https://wasi.dev/) does not run an x86-64 ELF file. Even with a new code generator, a port would need runtime and filesystem adapters, an isolation design and a separate decision about proof targets. A browser could be a client of a Linux deployment, but this project supplies neither a browser engine nor a public network endpoint.
