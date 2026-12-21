# QCP v2.2.1 Release Notes

QCP v2.2.1 adds an Isabelle/HOL backend, upgrades the Rocq toolchain to 9.1.0, and improves support for function-pointer specifications, structs, and integer expressions.

## What's New

### Isabelle/HOL Support

- Added formal libraries for separation logic, storage, arrays, and function specifications, together with generation of program verification conditions, strategy correctness goals, and proof templates.
- Added Windows and Linux generation and checking scripts, integrated the backend into the unified verification workflow, and expanded tutorial, algorithm, and Codeforces examples.
- Uses Isabelle2025-2 and the repository-pinned AFP snapshot. See the [Isabelle guide](../Isabelle/README.md) for installation and checking instructions. The `project` checking mode retains registered external-auto trust; `strict` requires complete kernel proofs.

### Rocq 9.1.0

- Upgraded to **Rocq 9.1.0, Stdlib 9.0.0, and Dune 3.21.0**, with corresponding migrations of the foundational libraries, strategies, and example proofs.
- Updated standard-library imports in generated files, Windows build entry points, and the Docker environment. VC generation now discovers Python automatically.

### Language and Specifications

- Added registration of function-pointer specifications for use in annotations and improved callback specification selection. Rocq function signatures now represent floating-point parameters and return values.
- Added support for struct compound literals and improved struct assignment, passing structs by value, and temporary-storage handling.
- Added support for prefix and postfix `++` / `--` expressions, including combinations with dereferencing according to C operator precedence.

## Improvements and Fixes

- Expanded comparator-based sorting, hash-table, libc/stdlib, and NOIP examples; updated application proofs including Mini-GMP and MiniSAT.
- Added Rocq array resources that represent arrays with multiple missing elements.
- Fixed integer promotion, narrowing, and boundary cases in signed 64-bit conversions; aligned `long`, integer literals, and `sizeof` types with the ILP32 and LP64 data models.
- Corrected shift safety conditions, preprocessor conditional evaluation, and logical-negation output for Rocq and Lean.
- Fixed cleanup of temporary struct resources, callback type copying, and memory management for floating-point array predicates.
- Fixed preservation of bindings needed by Isabelle postconditions, Rocq tuple arguments, and specification type qualification.

## Binary Access

Starting with QCP 2.2.1, binary tools are available on request. Email
[caoqinxiang@sjtu.edu.cn](mailto:caoqinxiang@sjtu.edu.cn) to request access
or an installation package. With an approved QIDE account, use the
[authenticated downloader](../docs/binaries.md) with `--version 2.2.1`.
See the [proof migration guide](V2-2-1.md) for upgrade instructions.
