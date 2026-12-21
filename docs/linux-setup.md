# Linux Setup

This guide assumes native Linux. If your host is Windows, use
[windows-setup.md](windows-setup.md) instead; see the root
[README](../README.md) for the WSL recommendation.

## Prerequisites

Git is required to clone the repository.

On Ubuntu or Debian, install the common download/build tools with:

```bash
sudo apt update
sudo apt install -y git
```

For other distributions, install Git with the system package manager. See the
official [Git download guide](https://git-scm.com/download/linux). Verify it
before continuing:

```bash
git --version
```

Then, clone the repository:

```bash
git clone --recurse-submodules https://github.com/QinxiangCao/QualifiedCProgramming.git
cd QualifiedCProgramming
```

To update an existing checkout, run:

```bash
git submodule sync --recursive
git submodule update --init --recursive
```

## Proof Backend Setup

For QIDE or VC generation on Linux x86-64, use a QIDE account with download
access and Python 3.8+ to download and verify the QCP 2.2.2 archive:

```bash
python3 scripts/qcp-download.py -o .tmp/qcp-downloads
```

Then [install the tools](../README.md#install-into-the-repository) in `bin/linux/`.
If you need access, [request a package](../README.md#request-and-verify-a-package-manually).
Skip the QCP tools when compiling existing proofs.

Choose one proof backend to install and use. If you are unsure, choose Rocq/Coq.

### Rocq/Coq

This repository requires **Rocq 9.1.0**. We recommend using opam to manage the Rocq installation. To install opam and dependencies on Ubuntu or Debian:

```bash
sudo apt update
sudo apt install -y opam build-essential bubblewrap libgmp-dev pkg-config
```

Create a `rocq-9.1.0` opam switch and install the exact toolchain versions:

```sh
opam init -y
opam update
opam switch create rocq-9.1.0 --no-switch \
  --packages=ocaml-base-compiler.4.14.2,rocq-core.9.1.0,coq-core.9.1.0,rocq-stdlib.9.0.0,dune.3.21.0
```

Link the repository once from its root:

```sh
opam switch link rocq-9.1.0 .
```

Activate the switch in each new terminal:

```sh
unset OPAMSWITCH
eval $(opam env --switch=rocq-9.1.0)
```

#### Build Rocq Files

From the repository root, build the core library first:

```sh
dune build Rocq/Verification/VCPrelude.vo -j4
```

To check one example, run
`dune build Rocq/examples/QCP_demos_tutorial/branch_destruct_goal_check.vo -j4`.
For all examples, run `dune build -j4`. Use `-j1` if memory is limited.

### Lean

Install Lean as described in [`../Lean/INSTALL.md`](../Lean/INSTALL.md), then
run the following from the QCP repository root. These commands do not use Rocq.

```bash
sh scripts/build-lean.sh build
sh scripts/build-lean.sh clean
```

You can also use the aggregate Makefile directly:

```bash
cd Lean
make build
make clean
```

### Isabelle/HOL

Use Isabelle2025-2 and the repository-locked AFP snapshot. Follow
[`Isabelle/INSTALL.md`](../Isabelle/INSTALL.md) for the installation and PATH
requirements, then run from the QCP repository root:

```sh
sh scripts/build-isabelle.sh build SimpleC_Printer_Interface_Tests
```

Rocq and Lean are not required for this backend. Program/strategy generation,
proof templates, and checking modes are covered by
[the Isabelle quick start](../Isabelle/docs/QUICKSTART.md).
Generation, library builds, and proof checks run natively on Linux. Docker is
optional for development and cross-platform testing, not a runtime prerequisite.
The agent workflow has additional systemd requirements; see the
[backend guide](../.agents/docs/isabelle-backend-en.md).

## VS Code Setup

- Configure QIDE according to [qide.md](qide.md).
- Configure VsRocq according to [vsrocq-setup.md](vsrocq-setup.md).

QIDE is for annotated C and symbolic execution. VsRocq is specific to Rocq;
Lean and Isabelle users should use their backend's proof editor instead.

## QCP Command-Line Tool

See the [CLI guide](qcp-cli.md) for your platform's `symexec` command and
the [generation guide](generation.md) to regenerate Rocq examples.

## MCP Setup

MCP is optional. Configure it according to [mcp-setup.md](mcp-setup.md).
