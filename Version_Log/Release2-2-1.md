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

## Binary Downloads

The four platform archives and **SHA256SUMS.txt** are attached to this release under **Assets**. The same versioned files are also available from **qua.codes**. QCP binaries are not committed to the source repository.

Use the **2.2.1** tools with this release's verification libraries and proof files. Each archive provides `symexec`, `StrategyCheck`, `lsp`, `mcp`, and `spec-check` (`.exe` on Windows). Binary licensing terms are in [LICENSE](../LICENSE).

| Platform | Release asset | qua.codes mirror | Installation directory |
| --- | --- | --- | --- |
| Windows x86-64 | [ZIP](https://github.com/QinxiangCao/QualifiedCProgramming/releases/download/QCP-V2.2.1/qcp-v2-2-1-win-binary.zip) | [ZIP](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-win-binary.zip) | `bin/windows/` |
| Linux x86-64 | [tar.gz](https://github.com/QinxiangCao/QualifiedCProgramming/releases/download/QCP-V2.2.1/qcp-v2-2-1-linux-binary.tar.gz) | [tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-linux-binary.tar.gz) | `bin/linux/` |
| macOS Apple Silicon | [tar.gz](https://github.com/QinxiangCao/QualifiedCProgramming/releases/download/QCP-V2.2.1/qcp-v2-2-1-mac-arm64-binary.tar.gz) | [tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-mac-arm64-binary.tar.gz) | `bin/macos-arm64/` |
| macOS Intel | [tar.gz](https://github.com/QinxiangCao/QualifiedCProgramming/releases/download/QCP-V2.2.1/qcp-v2-2-1-mac-x86-64-binary.tar.gz) | [tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/qcp-v2-2-1-mac-x86-64-binary.tar.gz) | `bin/macos-x86_64/` |

Verify each archive against [SHA256SUMS.txt](https://github.com/QinxiangCao/QualifiedCProgramming/releases/download/QCP-V2.2.1/SHA256SUMS.txt) ([qua.codes mirror](https://www.qua.codes/downloads/binaries/qcp-v2-2-1/SHA256SUMS.txt)) before extracting it. Install the archive's `bin/<platform>/` contents into the repository, preserving the repository's license file. See the [binary installation guide](../docs/binaries.md) for verification and installation commands, and the [2.2.1 proof migration guide](V2-2-1.md) for migration steps.
