# Generating Verification Files

Generate Rocq verification files from `QCP_examples/` using Dune or the Python
runner (Python 3.10 or later). Run commands from the repository root.

Before generating files, [download and install the QCP 2.2.0 binaries](binaries.md).
Starting with 2.2.0, GitHub distributes the sources and proofs without the QCP
executables. Keep the generator and Rocq/Lean files on the same release.

Dune generation aliases invoke `python3`. On Windows, if Python is available
only as `python`, use the Python runner below with `python scripts/generate.py`.
To compile the checked-in Rocq files without invoking generation aliases, use
`dune build -j4 Rocq/` (PowerShell: `.\dune.cmd build -j4 Rocq/`).

## Dune

Generate files for all C programs and non-builtin strategies:

```sh
dune build -j4 @gen-vcs
```

For individual inputs, use paths relative to `QCP_examples/`:

```sh
dune build @gen-vcs/QCP_demos_LLM/simple_arith/add.c
dune build @gen-vcs/verification/array2.strategies
```

To generate every C program and non-builtin strategy below a directory, build
the corresponding directory below `gen-vcs/` (the trailing slash is optional):

```sh
dune build -j16 gen-vcs/LLM_bench/
dune build -j16 gen-vcs/LLM_bench/Algorithms/
```

These directory targets are opt-in; a plain `dune build` does not run VC
generation.

Dune shows differences without updating source files. Accept them with
`dune promote`, or generate and accept changes together:

```sh
dune build -j4 @gen-vcs --auto-promote
```

Existing manual proofs in the source tree are preserved. Missing manual proofs
will be initialized from the generated template manual proof upon promotion.

If generation stops because configuration or builtin exports changed, promote
those changes and rerun the command. This also applies with `--auto-promote`.

## Python runner

```sh
# List all tasks without generating files
python3 scripts/generate.py --list
# Generate all tasks with 4 parallel jobs (default is 1)
python3 scripts/generate.py --jobs 4
# Or select one or more task types to generate:
python3 scripts/generate.py program --jobs 4
python3 scripts/generate.py strategy --jobs 4
```

Existing manual proofs are preserved; no promotion step is needed.

Select individual C inputs with repeatable `--case` arguments. For the
function-pointer tutorial and comparator-based quicksort:

```sh
python3 scripts/generate.py --case QCP_examples/QCP_demos_tutorial/func_ptr.c --case QCP_examples/LLM_bench/Algorithms/quicksort_func_ptr/quicksort.c
make -C Rocq examples-function-pointers
```

Add `--list` to inspect the selected inputs without generating files.
`make -C Rocq clean-examples-function-pointers` removes only these examples'
Make build products. The tutorial is also included in
`examples-qcp-demo-feature-cases`; the usual tutorial and benchmark groups
continue to discover both examples automatically.

Both examples have Rocq proofs. Concrete callbacks require an explicit
function-environment contract in the current generator; the C comments explain
this requirement. The quicksort comparator follows the natural ascending
integer order, with its result interpreted by sign.

## Maintainer workflows

### Lean bulk refresh (generation only)

The Lean inventory uses **the same C and strategy inputs and exclusions as Rocq,
with `Applications_human/` additionally excluded**. Both backends share
`scripts/generation_tasks.py`'s `EXCLUDED` list. Lean also consumes the builtin
strategy snapshots produced by Rocq's builtin export. Existing Lean aliases and
strategy bridge destinations are retained. Refresh the inventory after adding
or excluding inputs; stale and excluded entries are removed:

```sh
python scripts/generate_lean.py --sync-manifest --list
python scripts/generate_lean.py --jobs 4 --bin-dir /path/to/current/binaries --report .tmp/lean-refresh.json
```

`scripts/generate-lean.sh all --jobs 4` and
`scripts/generate-lean.ps1 -Scope all -Jobs 4` delegate to the same runner.
Use `--case QCP_examples/.../example.c` to retry an individual input.
The runners support the tutorial, human demos, LLM demos, benchmarks,
`test_code_verify`, `stdlib` and verification strategy scopes.

Each input is generated into its own staging directory. Only successful,
complete outputs are published. Goals, goal checks, generated definitions and
unchanged generator-style `sorry`-only auto templates are refreshed. Existing
manual/strategy proofs and auto files containing actual proofs or custom content
are preserved; missing proof files are initialized from generator templates.
A failed generator process leaves existing files untouched. Publication skips
identical contents and replaces each updated file atomically; a publication
error is reported separately from the generator's exit code, with its staging
directory retained for diagnosis or retry. Failed inputs remain in the manifest
and JSON report with their command and diagnostic log. Other inputs continue. The default
per-input timeout is 3600 seconds and can be changed with `--timeout`. Some
benchmark inputs take more than 15 minutes with the current generator.

No proof checking or repair is performed by this command. Successful generation
does not establish that generated imports resolve or that existing proofs still
compile. Additional example libraries are exposed by the root and examples
Lake files for later proof work.

All Python generators also respect `QCP_BIN_DIR`. Setting it pins the exact
tool directory; missing tools are errors rather than falling back to an older
installed binary. Leave it unset to use the downloaded tools in `bin/`,
with PATH as a fallback.

### Lean case verification

For agent-driven verification, follow [AGENTS.md](../AGENTS.md) and the
controller workflow included in this checkout. The generation commands above
can also be used directly for Lean; see the [Lean build guide](../Lean/README.md)
for proof checking. Generating a goal or compiling a proof template is not
proof acceptance: complete the manual proofs and check the corresponding
verification assembly with the repository-pinned Lean toolchain.

### Dune maintenance

Whenever the source layout changes, regenerate the Dune configuration:

```sh
dune build @gen-dune-config --auto-promote
```

When updating the QCP binaries in `bin/`, regenerate the builtin strategies and
verification files:

```sh
dune build @gen-builtin --auto-promote
# Or with the Python runner:
# python3 scripts/generate.py builtin

# Then check the proofs:
dune build -j4 Rocq/Verification/BuiltIn/
```
