# QCP: A Separation Logic Based C Verification Tool

QCP verifies annotated C programs by symbolic execution and emits proof
obligations for a proof backend. QCP supports both Rocq/Coq and Lean as formal
proof backends.

This checkout contains **QCP 2.2.0**. See the
[2.2.0 proof porting guide](Version_Log/V2-2-0.md) for changes from
earlier versions.

## Download QCP Binaries

Starting with **2.2.0**, QCP binaries are distributed through **qua.codes**;
the GitHub repository and GitHub Releases no longer include QCP binaries.
Download the archive for your platform, verify it against
[SHA256SUMS.txt](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/SHA256SUMS.txt),
then extract its `bin/` directory into the repository root.

| Platform | QCP 2.2.0 archive | Installed directory |
| --- | --- | --- |
| Windows | [ZIP](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/qcp-v2-2-0-win-binary.zip) | `bin/windows/` |
| Linux | [tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/qcp-v2-2-0-linux-binary.tar.gz) | `bin/linux/` |
| macOS Apple Silicon | [tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/qcp-v2-2-0-mac-arm64-binary.tar.gz) | `bin/macos-arm64/` |
| macOS Intel | [tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/qcp-v2-2-0-mac-x86-64-binary.tar.gz) | `bin/macos-x86_64/` |

Each archive provides `symexec`, `StrategyCheck`, `lsp`, `mcp`, and
`spec-check` (with `.exe` on Windows). Use the 2.2.0 tools with the 2.2.0
Rocq/Lean files. Follow the [download and checksum instructions](docs/binaries.md)
before generating verification files or configuring QIDE/MCP. Binary licensing
terms are in [LICENSE](LICENSE).

## Getting Started

Choose one proof backend. If unsure, start with Rocq/Coq, which currently has
the broadest support. Lean is a work in progress and supports only a subset of
the examples.

- **Rocq/Coq backend:** use Coq 8.20.1. The checker command names remain
  `coqc`, `coqtop`, and `coqdep`. Rocq 9.x is not supported.
- **Lean backend:** use the repository-pinned Lean toolchain under
  `Lean/lean-toolchain`. The setup scripts install or activate the matching
  Lean/Lake version.

Open the guide for your platform and install only the proof backend you plan to
use.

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

## Verification Workflow

1. Annotate a C program with specifications. Use [QIDE](docs/qide.md) for
   interactive symbolic execution and assertion inspection.
2. Generate Rocq/Coq or Lean verification files with
   [`symexec`](docs/qcp-cli.md). For Rocq files from `QCP_examples/`, see
   [Generating verification files](docs/generation.md).
3. Complete the remaining manual proofs in the generated files.
4. Check the proofs with the selected backend: Rocq/Coq or Lean.

## Repository Layout

- `QCP_examples/`: annotated C input examples; `verification/` holds the
  shared verification foundation, and `stdlib/`
  holds C standard-library specifications.
- `Rocq/`: Rocq/Coq libraries and generated verification artifacts.
- `Lean/`: Lean 4 migration and supporting Lake packages.
- `bin/`: local installation directory for the separately downloaded QCP
  executables; its contents are not tracked by Git.
- `scripts/`: setup and build helpers.
- `tutorial/`: step-by-step QCP usage notes.
- `mcp/`: QCP and Rocq MCP integrations.
- `.agents/`, `AGENTS.md`: agent workflow contracts; Windows agent adaptation is
  documented in the [Windows workflow guide](.agents/skills/verification-orchestrator/docs/windows.md).
