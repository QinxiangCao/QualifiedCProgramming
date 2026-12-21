# macOS Setup

This guide assumes native macOS.

## Prerequisites

Git is required to clone the repository.

Install Apple's Command Line Tools to obtain Git:

```bash
xcode-select --install
git --version
```

Alternatively, install current packages with Homebrew. See the official
[Git macOS guide](https://git-scm.com/download/mac) for other options.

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

For QIDE or VC generation, use a QIDE account with download access and Python
3.8+ to download and verify the QCP 2.2.2 archive for Apple Silicon or Intel:

```bash
python3 scripts/qcp-download.py -o .tmp/qcp-downloads
```

Then [install the tools](../README.md#install-into-the-repository) for your Mac.
If you need access, [request a package](../README.md#request-and-verify-a-package-manually).
Skip the QCP tools when compiling existing proofs.

## Proof Backend Setup

Choose one proof backend to install and use. If you are unsure, choose Rocq/Coq.

### Rocq/Coq

This repository requires **Rocq 9.1.0**. Install opam through
[Homebrew](https://brew.sh/):

```bash
brew install opam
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

The project's supported Isabelle-enabled printers target Windows/Linux x86-64;
macOS release and end-to-end workflow acceptance are not included. Do not treat
the common macOS `symexec` binary as an Isabelle-enabled release. See
[the Isabelle installation guide](../Isabelle/INSTALL.md) for the supported
configuration and current limits.

## VS Code Setup

- Configure QIDE according to [qide.md](qide.md).
- Configure VsRocq according to [vsrocq-setup.md](vsrocq-setup.md).

QIDE is for annotated C; the proof editor depends on the selected backend.
VsRocq is needed only for interactive Rocq proofs, not Lean proofs.

## QCP Command-Line Tool

See the [CLI guide](qcp-cli.md) for your platform's `symexec` command and
the [generation guide](generation.md) to regenerate Rocq examples.

## MCP Setup

MCP is optional. Configure it according to [mcp-setup.md](mcp-setup.md).
