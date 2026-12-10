# QCP Isabelle Backend

This directory provides Isabelle/HOL libraries, C separation logic, printer
support, and verification examples. Isabelle is an alternative to Rocq or Lean;
only the selected proof assistant is required.

Use **Isabelle2025-2** and the AFP release in [afp.lock.json](afp.lock.json).
Bundled printer and workflow support covers Windows and Linux x86-64.
Linux runs natively; Docker is optional for development and cross-platform testing.

## Getting started

Run commands from the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session SimpleC_Printer_Interface_Tests
.\scripts\generate-isabelle.ps1 --case LLM_bench/Algorithms/bubble_sort --output .tmp/bubble_sort
.\scripts\check-isabelle-generated.ps1 .tmp/bubble_sort --mode goals
```

```sh
sh scripts/build-isabelle.sh build SimpleC_Printer_Interface_Tests
sh scripts/generate-isabelle.sh --case LLM_bench/Algorithms/bubble_sort --output .tmp/bubble_sort
sh scripts/check-isabelle-generated.sh .tmp/bubble_sort --mode goals
```

See [Installation](INSTALL.md) and [Quick start](docs/QUICKSTART.md).
Generated templates contain `sorry`; generation or loading is not a completed proof.

## Libraries

| Directory | Purpose | Session |
| --- | --- | --- |
| [Common](Common/README.md) | C type tags and basic operations | `SimpleC_Common` |
| [CoreLang](CoreLang/README.md) | Recursive C types and function signatures | Part of `SimpleC_SL` |
| [proper_support](proper_support/README.md) | `Proper` and relation preservation | `Proper_Support` |
| [listlib](listlib/README.md) | Lists, indices, prefixes, and subsequences | `ListLib` |
| [compcert_lib](compcert_lib/README.md) | Fixed-width integers and bit operations | `CompCert_Lib` |
| [sets](sets/README.md) | Abstract sets, relations, and closures | `SetsClass` |
| [MaxMinLib](MaxMinLib/README.md) | Extrema over explicit total orders | `MaxMinLib` |
| [GraphLib](GraphLib/README.md) | Graphs, paths, and graph properties | `GraphLib` |
| [fixedpoints](fixedpoints/README.md) | Orders, continuity, and fixed points | `FP` |
| [auxlibs](auxlibs/README.md) | Equality decisions, trees, maps, and arithmetic | `AUXLib` |
| [SumLib](SumLib/README.md) | Finite integer sums | `SumLib` |
| [MonadLib](MonadLib/README.md) | Relational programs and Hoare reasoning | `MonadLib` |
| [tracelib](tracelib/README.md) | Traces and ghost state | `TraceLib` |
| [cdcllib](cdcllib/README.md) | SAT and CDCL interfaces | `CDCLLib` |
| [algorithms](algorithms/README.md) | Abstract algorithm models | `Algorithms` |
| [unifysl](unifysl/README.md) | Object logics and separation algebras | `Unifysl` |
| [SeparationLogic](SeparationLogic/README.md) | C assertions, storage, arrays, and function specifications | `SimpleC_SL` |
| [IEEE support](SeparationLogic/Support/ieee_support/README.md) | AFP floating-point support | `SimpleC_IEEE_Support` |

Each library README lists its scope, imports, and test session. A directory does
not necessarily include every file in its Rocq counterpart.

## Build and proof checks

Omit the session argument to build public libraries and functional tests.
`Library_Integration_Tests` checks combined imports. Builds reuse valid parent
heaps; cleaning is not required before an ordinary build.

[Examples](examples/README.md) use independent sessions outside the global
[ROOTS](ROOTS). Case libraries and proof-helper libraries are optional.
Strategies are shared under their source owner's `Strategies/<name>/` directory.

See [Validation](docs/VALIDATION.md) for goals, templates, project, and strict
checks. The project mode retains registered external-auto trust; strict mode
requires complete kernel proofs.

## Documentation

- [Printer interface](CPredInterface/README.md)
- [Notation reference](docs/NOTATION.md)
- [Representation conditions](docs/REPRESENTATION_CONDITIONS.md)
- [Agent workflow](../.agents/docs/isabelle-backend.md)
- [Documentation index](docs/README.md)

The representation guide records the excluded address axiom, the public
`all_list` gap, GlobalStrings, and type restrictions. Local maintenance reports
and task histories are not needed for normal use.
