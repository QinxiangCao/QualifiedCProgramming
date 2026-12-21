# QCP: A Separation Logic Based C Verification Tool

QCP verifies annotated C programs by symbolic execution and emits proof
obligations for a proof backend. QCP provides Rocq/Coq, Lean, and Isabelle/HOL
as formal proof backends.

This checkout contains **QCP 2.2.2**. See the [release notes](https://github.com/QinxiangCao/QualifiedCProgramming/releases/tag/QCP-V2.2.2).

## Licensing and Support

QCP's binary tools are commercial software. **Starting with QCP 2.2.1, we no
longer offer binaries for public download.** If your QIDE account has download
access, [download and install the tools](#install-qcp-binaries). To request
access or an installation package, discuss commercial licensing, or get support, email
[caoqinxiang@sjtu.edu.cn](mailto:caoqinxiang@sjtu.edu.cn).

- Universities and research institutes in China can continue to use all versions
  of the QCP binaries free of charge for non-commercial teaching and research.
- Commercial use of the binaries requires prior authorization and payment of
  the applicable license fee.
- We provide free technical support to research institutions and our partners.

The open-source components retain their existing licenses. See [LICENSE](LICENSE)
for the full terms.

## Getting Started

Follow the platform guide below to clone the repository and build existing
proofs. For QIDE or VC generation, also [install the QCP binaries](#install-qcp-binaries).

Choose one proof backend. If unsure, start with Rocq/Coq, which currently has
the broadest support. Lean is a work in progress and supports only a subset of
the examples.

- **Rocq/Coq backend:** the Dune build targets Rocq 9.1.0. Use a minimal opam
  switch on Linux/macOS and Rocq Platform 2026.07.0 on Windows. See the
  [Rocq toolchain](Rocq/README.md) for exact versions and build instructions.
- **Lean backend:** use the repository-pinned Lean toolchain under
  `Lean/lean-toolchain`. The setup scripts install or activate the matching
  Lean/Lake version.
- **Isabelle/HOL backend:** use Isabelle2025-2 and the locked AFP snapshot.
  Windows/Linux x86-64 support includes libraries, program and strategy generation,
  and the unified agent workflow. Start with [the Isabelle guide](Isabelle/README.md)
  for installation, supported examples, and proof-checking modes.

| Platform | Guide |
| --- | --- |
| Windows | [docs/windows-setup.md](docs/windows-setup.md) |
| Linux | [docs/linux-setup.md](docs/linux-setup.md) |
| macOS | [docs/macos-setup.md](docs/macos-setup.md) |

Windows users are suggested to use native PowerShell instead of WSL, especially
for beginners. WSL complicates Windows/Linux paths and editor tooling.

> Docker users can use the [devcontainer setup](docs/container-setup.md)
> for a quick reproducible Rocq environment. It is not needed for normal use;
> beginners should follow the platform guides above.

## Install QCP Binaries

### Download with a QIDE account

If your account has download access, run [the downloader](scripts/qcp-download.py)
from the repository root in an interactive terminal. It requires Python 3.8+
and uses only the standard library.

```powershell
# Windows PowerShell
py -3 scripts/qcp-download.py -o .tmp/qcp-downloads
```

```sh
# Linux or macOS
python3 scripts/qcp-download.py -o .tmp/qcp-downloads
```

Enter your QIDE username and password when prompted. Password input is hidden.
The script saves no credentials. It detects your platform, downloads the QCP
2.2.2 archive, and verifies its SHA-256 against the server's `SHA256SUMS.txt`.
Once you see `SHA-256 verified`, [install the archive](#install-into-the-repository).
The script does not extract or run the tools.

- To refresh an existing archive, add `--force`. The script replaces it only
  after the new download passes verification.
- The default is `--version 2.2.2`. For a 2.2.1 checkout, use `--version 2.2.1`
  and replace `qcp-v2-2-2` with `qcp-v2-2-1` in the commands below.
- To download for a different machine, use `--platform windows`, `--platform linux`,
  `--platform mac-arm64`, or `--platform mac-x86-64`.

Each archive includes `symexec`, `StrategyCheck`, `lsp`, `mcp`, and `spec-check`.

| Platform | Archive | Install directory |
| --- | --- | --- |
| Windows x86-64 | `qcp-v2-2-2-win-binary.zip` | `bin/windows/` |
| Linux x86-64 | `qcp-v2-2-2-linux-binary.tar.gz` | `bin/linux/` |
| macOS Apple Silicon | `qcp-v2-2-2-mac-arm64-binary.tar.gz` | `bin/macos-arm64/` |
| macOS Intel | `qcp-v2-2-2-mac-x86-64-binary.tar.gz` | `bin/macos-x86_64/` |

### Request and verify a package manually

If you lack download access (HTTP 403), email
[caoqinxiang@sjtu.edu.cn](mailto:caoqinxiang@sjtu.edu.cn) with your operating
system and CPU architecture to request access or an installation package.
For a package received directly, save the archive and its matching
`SHA256SUMS.txt` in `.tmp/qcp-downloads/` and run the appropriate command
from the repository root:

```powershell
# Windows PowerShell
Get-FileHash .tmp/qcp-downloads/qcp-v2-2-2-win-binary.zip -Algorithm SHA256
Get-Content .tmp/qcp-downloads/SHA256SUMS.txt
```

```sh
# Linux
sha256sum .tmp/qcp-downloads/qcp-v2-2-2-linux-binary.tar.gz
cat .tmp/qcp-downloads/SHA256SUMS.txt

# macOS: use mac-x86-64 instead of mac-arm64 on Intel Macs
shasum -a 256 .tmp/qcp-downloads/qcp-v2-2-2-mac-arm64-binary.tar.gz
cat .tmp/qcp-downloads/SHA256SUMS.txt
```

Compare the computed hash with the entry for the **exact archive filename** in
`SHA256SUMS.txt` (hexadecimal letter case does not matter). Extract and run the
tools only when the hashes match. For each update, use the checksum file
provided with that release.

### Install into the repository

The archives already contain `bin/<platform>/...` and a `LICENSE` file.
Run these commands from the repository root after verification to install the
tools at the paths expected by the repository scripts.

Windows PowerShell:

```powershell
Expand-Archive -LiteralPath .tmp/qcp-downloads/qcp-v2-2-2-win-binary.zip -DestinationPath .tmp/qcp-downloads/windows -Force
New-Item -ItemType Directory -Force bin/windows | Out-Null
Copy-Item .tmp/qcp-downloads/windows/bin/windows/* bin/windows/ -Force
.\bin\windows\symexec.exe --help
```

Linux:

```sh
tar -xzf .tmp/qcp-downloads/qcp-v2-2-2-linux-binary.tar.gz -C . bin/linux
bin/linux/symexec --help
```

macOS (Apple Silicon; for Intel, replace `mac-arm64` with `mac-x86-64` in the
archive name and `macos-arm64` with `macos-x86_64` in the install directory):

```sh
tar -xzf .tmp/qcp-downloads/qcp-v2-2-2-mac-arm64-binary.tar.gz -C . bin/macos-arm64
bin/macos-arm64/symexec --help
```

The tar archives preserve executable permissions. `bin/` and `.tmp/` are
ignored by Git. Do not commit the binaries. Existing generation,
QIDE, and MCP configurations continue to use the `bin/<platform>/` paths.
Backend requirements and Isabelle platform support remain documented in the
platform guides linked under Getting Started.

## Verification Workflow

1. Annotate a C program with specifications. Use [QIDE](docs/qide.md) for
   interactive symbolic execution and assertion inspection.
2. Generate Rocq/Coq, Lean, or Isabelle/HOL verification files with
   [`symexec`](docs/qcp-cli.md). For Rocq files from `QCP_examples/`, see
   [Generating verification files](docs/generation.md).
3. Complete the remaining manual proofs in the generated files.
4. Check the proofs with the selected backend: Rocq/Coq, Lean, or Isabelle/HOL.

## Repository Layout

- `QCP_examples/`: annotated C input examples; `verification/` holds the
  shared verification foundation, and `stdlib/`
  holds C standard-library specifications.
- `Rocq/`: Rocq/Coq libraries and generated verification artifacts.
- `Lean/`: Lean 4 migration and supporting Lake packages.
- `Isabelle/`: Isabelle/HOL libraries, printer interfaces, functional tests,
  examples and AFP dependency setup; migration audit materials are separate.
- `bin/`: local installation directory for QCP executables, excluded from Git.
- `scripts/`: setup and build helpers.
- `tutorial/`: step-by-step QCP usage notes.
- `mcp/`: QCP and Rocq MCP integrations.
- `.agents/`, `AGENTS.md`: agent workflow contracts; Windows agent adaptation is
  documented in the [Windows workflow guide](.agents/skills/verification-orchestrator/docs/windows.md).
