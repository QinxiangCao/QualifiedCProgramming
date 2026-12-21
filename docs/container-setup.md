# Container Setup

Docker/devcontainer is an optional Rocq-only environment. Use it if you already
work with containers or want an isolated Linux-based setup.

## What This Supports

- Rocq 9.1.0 with Stdlib 9.0.0, Dune 3.21.0, and OCaml 4.14.2
- The QCP core Rocq libraries, built with Dune
- VS Code devcontainer workflow

It does not install Lean and does not replace the native Windows/Linux/macOS
setup guides.

## Prerequisites

Install Docker. For the devcontainer, also install VS Code and its Dev Containers extension.

## Build the Docker Image

Building the existing Rocq proofs does not require QCP binaries. For QIDE or
VC generation in a Linux x86-64 container, follow the
[QCP installation instructions](../README.md#install-qcp-binaries) to download,
verify, and install the tools in `bin/linux/`. When downloading on the host,
add `--platform linux` to the download command, even on Windows or macOS.
Enter credentials in an interactive terminal outside the Docker build.

The Dockerfile installs the pinned toolchain through opam to match the native
setup. From the repository root:

```sh
docker build -t qcp:rocq-9.1.0 .
```

The image uses four jobs for opam and Dune. Pass `--build-arg MAKE_JOBS=2`
on a memory-constrained machine.

To check the toolchain and compile a tutorial's verification conditions and proofs:

```sh
docker run --rm qcp:rocq-9.1.0 rocq --version
docker run --rm qcp:rocq-9.1.0 dune build -j4 \
  Rocq/examples/QCP_demos_tutorial/branch_destruct_goal_check.vo
```

## Use the VS Code Devcontainer

1. Build `qcp:rocq-9.1.0` as shown above, then open the repository root in VS Code.
2. Run `Dev Containers: Reopen in Container` from the command palette.
3. Let VS Code start the container from the local image.

The image includes the compiled core libraries. Run `dune build -j4` in
the container to build the examples too.
