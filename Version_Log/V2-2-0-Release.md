# QCP v2.2.0 Release Notes

QCP v2.2.0 builds on v2.2.0beta with more reliable variable scoping and proof generation, expanded struct support, and updated Rocq and Lean proofs. This release also adds specification-aware annotation selectors, strengthens array and string resource handling, and improves interactive tooling.

## Binary Downloads

Starting with v2.2.0, QCP binaries are distributed separately through **qua.codes**, rather than being committed to the GitHub repository or attached to GitHub Releases. Download the archive for your platform and verify it against [SHA256SUMS.txt](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/SHA256SUMS.txt).

| Platform | Download | Installation directory |
| --- | --- | --- |
| Windows | [ZIP](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/qcp-v2-2-0-win-binary.zip) | `bin/windows/` |
| Linux | [tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/qcp-v2-2-0-linux-binary.tar.gz) | `bin/linux/` |
| macOS Apple Silicon | [tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/qcp-v2-2-0-mac-arm64-binary.tar.gz) | `bin/macos-arm64/` |
| macOS Intel | [tar.gz](https://www.qua.codes/downloads/binaries/qcp-v2-2-0/qcp-v2-2-0-mac-x86-64-binary.tar.gz) | `bin/macos-x86_64/` |

Extract the archive's `bin/` directory into the repository root, keeping the repository's license file intact. Existing checked-in proof files can be built without QCP binaries; regenerating verification conditions requires the separately installed tools.

## What's New

### Specification-Aware Annotation Selection

- Added selectors such as `$ (first) ready` to restrict an annotation to a named function specification and branch.
- Extended specification selection to individual cases in assertions and loop invariants.
- Bound shared annotations separately in each selected specification, keeping its `With`, type parameters, `Given` declarations, and entry-value bindings distinct.

### Struct Compound Literals and Record Operations

- Added parsing, type checking, and symbolic execution for struct compound literals, including nested and designated initializers.
- Tracked anonymous compound-literal storage according to C block scope.
- Extended generated record strategies for field updates, struct arrays, assignment, and temporary storage used by record-valued arguments and expressions.

### New Verified Examples

- Added Rocq function-pointer tutorials and comparator-based quicksort, with dedicated proof-checking targets.
- Added Mini-GMP Gaussian-elimination tests with Rocq proofs for row-operation round trips, solution checking, and their matrix helpers. A successful solution check establishes the solver's success condition; a failed check does not establish unsolvability.

## Improvements

### Variable Binding and Proof Generation

- Reworked specification and logical-type binding around a locally nameless representation and explicit binder contexts, separating variable identity from printed names.
- Preserved caller variables, return binders, and shared `Given` declarations across calls, scope exit, and branch joins.
- Parameterized Rocq defaults for abstract and nested types through `Inhabited` instances, replacing generated default-value variables where appropriate.
- Made Rocq and Lean printers use explicit naming contexts and scope-aware quantification, reducing accidental variable capture and name collisions.

### Resource Strategies and Verification Libraries

- Added builtin conversions from initialized and mixed arrays to uninitialized arrays, with corresponding Rocq and Lean strategy proofs.
- Strengthened string-resource extraction with actual non-membership checks and exclusive character ownership.
- Extended concurrent function-pointer assertion support in the Rocq and Lean libraries.
- Updated Lean monadic, array, storage, and supporting graph libraries used by the refreshed examples.

### Application Proofs and Build Tools

- Ported affected Rocq proofs for CDCL, MiniSAT, Mini-GMP, reference-counted type inference, convex hull, and algorithm benchmarks to the regenerated obligations.
- Updated Lean benchmark models, supporting lemmas, strategies, and manual proofs, including graph algorithms and Codeforces examples.
- Split large Rocq proof developments into smaller modules and added scratch-proof and failure-queue helpers.
- Added repeatable `--case` selection to the shared generation runner and atomic publication of refreshed Lean outputs.
- Enabled macOS x86-64 builds in the default generator CI pipeline.

## Bug Fixes

- Weakened `addr_of_arrow_field_inv` in both Rocq and Lean: equal field addresses now imply `eval_addr_expr x = eval_addr_expr y`, rather than syntactic equality `x = y`. The old axiom could contradict the existing address-equivalence rules and derive `False`. Updated the affected LiteOS proofs to use semantic address equalities. This corrects an overstrong axiom; the replacement remains an explicit model assumption.
- Fixed program-address identity across branch joins, preventing local storage addresses from becoming spurious logical quantifiers.
- Fixed polymorphic callback type cloning, scoped substitutions, and return-value instantiation in specification postconditions.
- Fixed partial-solve obligations that lost caller resources or binder scope.
- Fixed record assignment and cleanup paths that could silently retain temporary storage or discard unresolved cleanup obligations.
- Fixed a double free when registering floating-point array predicates for record strategies.
- Fixed string strategies that could confuse lookup markers with non-membership evidence or duplicate character ownership.
- Fixed Lean import placement, proof-module qualification, floating-point storage printing, and stale graph-library dependency paths.
- Fixed compatibility with wide integer constants and builtin 128-bit integer aliases.
- Fixed MCP sessions losing verification conditions between commands, failing to write proof-goal files, or terminating after recoverable command errors.

## Migration Notes

Update the generator, verification libraries, and builtin strategies together before regenerating goals and porting manual proofs.

- **Binary installation:** a source checkout no longer installs QCP executables. Download the matching v2.2.0 archive into `bin/<platform>/`, or point `QCP_BIN_DIR` directly to the executable directory for the Python generation tools.
- **Address inversion:** proofs using `addr_of_arrow_field_inv` must reason about evaluated addresses. Do not use the result to identify or discriminate expression constructors; rewrite using the semantic address equations instead.
- **Default values:** use the current `Inhabited` instance. For an in-bounds list read, prove the index bound before using `Znth_indep` to reconcile defaults; retain defaults whose out-of-bounds behavior is part of the specification.
- **Binder order:** compare regenerated statements and update both introductions and explicit lemma arguments. Printed names and witness numbers are not stable variable identities.
- **Annotation scope:** use specification selectors when an annotation refers to names available only in one specification. A branch-only selector does not restrict which specifications type-check the annotation.
- **Array goals:** builtin conversions may remove spatial subgoals or leave only pure obligations. Remove obsolete resource-conversion steps and update split-lemma applications to match the new goals.
- **String resources:** preserve the remaining array resource when extracting a character, and account for the terminating zero in literal-array lengths.
- **Proof checks:** rebuild the affected strategy and program checks after regeneration. Successful compilation and the absence of proof placeholders are separate checks.

For detailed migration steps, see the [v2.2.0 Proof Porting Guide](V2-2-0.md).

---

Happy verifying with QCP v2.2.0!
