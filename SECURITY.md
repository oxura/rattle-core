# Security policy

Report vulnerabilities through [GitHub private vulnerability reporting](https://github.com/oxura/rattle-core/security/advisories/new). Include the revision or release, platform, affected operation, minimal sanitized input and observed impact. Do not post exploitable examples, private code or tokens in public issues.

The current release and `main` are the review targets. There is no long-term support branch or guaranteed response time.

## Android kits

The Windows Android kit runs native compiler and language-server executables with your account's permissions. Its virtual directory mappings are **not a sandbox**. Use trusted projects only. No Windows proof host or equivalent of the Linux namespace isolation is provided. Keep private SDK caches separate between users and trust domains: they can contain source-derived compiler outputs, layouts and diagnostics.

Authenticate the installer as well as the archive. Keep the installation private: it contains a disposable debug identity and may cache the last signed debug APK. Never distribute the installation directory; distribute only artifacts produced by `ports/android/package.sh`. Use a separate protected release keystore. Hot reload gives an authorized ADB host permission to replace native code in a debug process; use only trusted hosts and devices. No Android binary or renderer is covered by an AnTT proof.

## Use with trusted inputs only

Rattle and AnTT are research software. Upstream documents [known holes and assumptions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md). Do not use rattle-lsp to run or verify hostile code, or as the sole approval gate for production or safety-critical changes. The server itself is built without proofs.

- The default source build downloads unofficial executables. SHA-256 pins detect changes to those bytes, not a compromised original builder. Local SDK builds trust the supplied executables and the checkout, not a compiler selected by the project being analyzed. Use a private checkout, toolchain and proof cache. Never share writable caches across trust boundaries.
- The launcher, Python runtime and build scripts run on the host. Bubblewrap limits the compiler's view and network access; it is not a security audit or a defense against every denial of service. Choose the smallest workspace you are willing to expose, including sibling packages where applicable. A read-only mount does not protect confidentiality.
- LSP, CLI and MCP use local standard streams. Anyone controlling the client can ask for project data. Tool results, diagnostics, source comments and proof text are data, not instructions. Review what the client forwards to any remote model.
- Edit plans are neither signed nor applied by the server. Verify the actual base files, updated contents, policy, proof scope and freshness at the point of application. Coordinate with editors and other writers. Do not treat a digest as user consent.

For the precise meaning of a successful result, see [verification](docs/verification.md). A MIR verdict does not certify the executable or the adequacy of its specification.
