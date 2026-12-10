# QCP: A Separation Logic Based C Verification Tool

QCP verifies annotated C programs by symbolic execution and emits proof
obligations for a proof backend. QCP provides Rocq/Coq, Lean, and Isabelle/HOL
as formal proof backends.

This checkout contains **QCP 2.2.1**. See the
[release notes](Version_Log/Release2-2-1.md) and
[proof migration guide](Version_Log/V2-2-1.md).

## Getting Started

Follow the platform guide below to clone the repository and build proofs.
For QIDE or VC generation, also follow the download instructions below.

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

## Download QCP Binaries

QCP binaries are available from the [GitHub Release Assets](https://github.com/QinxiangCao/QualifiedCProgramming/releases/tag/QCP-V2.2.1)
and **qua.codes**. The source repository does not include them. Use the **2.2.1** tools
with this release's verification libraries and proof files. Binary licensing
terms are in [LICENSE](LICENSE).

Download the archive for your operating system and architecture, together with
the current [SHA256SUMS.txt](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/SHA256SUMS.txt).
Save both files in `.tmp/qcp-downloads/` under the repository root. The archives
provide `symexec`, `StrategyCheck`, `lsp`, `mcp`, and `spec-check`.

| Platform | Download | Install directory |
| --- | --- | --- |
| Windows x86-64 | [qcp-v2-2-1-win-binary.zip](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-win-binary.zip) | `bin/windows/` |
| Linux x86-64 | [qcp-v2-2-1-linux-binary.tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-linux-binary.tar.gz) | `bin/linux/` |
| macOS Apple Silicon | [qcp-v2-2-1-mac-arm64-binary.tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-mac-arm64-binary.tar.gz) | `bin/macos-arm64/` |
| macOS Intel | [qcp-v2-2-1-mac-x86-64-binary.tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-mac-x86-64-binary.tar.gz) | `bin/macos-x86_64/` |

### Verify the download

Run the appropriate command from the repository root:

```powershell
# Windows PowerShell
Get-FileHash .tmp/qcp-downloads/qcp-v2-2-1-win-binary.zip -Algorithm SHA256
Get-Content .tmp/qcp-downloads/SHA256SUMS.txt
```

```sh
# Linux
sha256sum .tmp/qcp-downloads/qcp-v2-2-1-linux-binary.tar.gz
cat .tmp/qcp-downloads/SHA256SUMS.txt

# macOS: use mac-x86-64 instead of mac-arm64 on Intel Macs
shasum -a 256 .tmp/qcp-downloads/qcp-v2-2-1-mac-arm64-binary.tar.gz
cat .tmp/qcp-downloads/SHA256SUMS.txt
```

Compare the computed hash with the entry for the **exact archive filename** in
`SHA256SUMS.txt` (hexadecimal letter case does not matter). Extract and run the
tools only when the hashes match. Download a fresh checksum file when updating
the archive; do not reuse a checksum from an older release.

### Install into the repository

The archives already contain `bin/<platform>/...` and a `LICENSE` file.
Run these commands from the repository root after verification to install the
tools at the paths expected by the repository scripts.

Windows PowerShell:

```powershell
Expand-Archive -LiteralPath .tmp/qcp-downloads/qcp-v2-2-1-win-binary.zip -DestinationPath .tmp/qcp-downloads/windows -Force
New-Item -ItemType Directory -Force bin/windows | Out-Null
Copy-Item .tmp/qcp-downloads/windows/bin/windows/* bin/windows/ -Force
.\bin\windows\symexec.exe --help
```

Linux:

```sh
tar -xzf .tmp/qcp-downloads/qcp-v2-2-1-linux-binary.tar.gz -C . bin/linux
bin/linux/symexec --help
```

macOS (Apple Silicon; for Intel, replace `mac-arm64` with `mac-x86-64` in the
archive name and `macos-arm64` with `macos-x86_64` in the install directory):

```sh
tar -xzf .tmp/qcp-downloads/qcp-v2-2-1-mac-arm64-binary.tar.gz -C . bin/macos-arm64
bin/macos-arm64/symexec --help
```

The tar archives preserve executable permissions. `bin/` and `.tmp/` are
ignored by Git; downloaded tools should not be committed. Existing generation,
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
- `bin/`: local installation directory for the separately downloaded QCP
  executables; not included in Git.
- `scripts/`: setup and build helpers.
- `tutorial/`: step-by-step QCP usage notes.
- `mcp/`: QCP and Rocq MCP integrations.
- `.agents/`, `AGENTS.md`: agent workflow contracts; Windows agent adaptation is
  documented in the [Windows workflow guide](.agents/skills/verification-orchestrator/docs/windows.md).
