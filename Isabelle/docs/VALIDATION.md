# Build and Proof Checks

Build success, template loading, QCP workflow completion, and complete kernel
proofs are different results.

## Libraries

Run from the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session SimpleC_Printer_Interface_Tests
.\scripts\build-isabelle.ps1 -Session Library_Integration_Tests
```

```sh
sh scripts/build-isabelle.sh build SimpleC_Printer_Interface_Tests
sh scripts/build-isabelle.sh build Library_Integration_Tests
```

Library builds use `quick_and_dirty=false` and reuse valid parent heaps.
The integration test checks combined imports, production-theory coverage, and
oracle dependencies.

## Generated packages

```text
python scripts/check-isabelle-generated.py <directory> --mode goals
python scripts/check-isabelle-generated.py <directory> --mode templates
python scripts/check-isabelle-generated.py <directory> --mode project
python scripts/check-isabelle-generated.py <directory> --mode strict
```

| Mode | Requirement |
| --- | --- |
| `goals` | Strict type checking of target definitions and the correctness interface |
| `templates` | Load the complete package; unfinished proofs are allowed |
| `project` | Prove manual obligations, helpers, case libraries, and required strategies; auto facts must match the generation record |
| `strict` | Prove every obligation and reject placeholders or oracles throughout proof dependencies |

In `project` mode, auto `sorry` facts are explicit external-trust assumptions, not
Isabelle proof certificates. Moving an unfinished manual obligation into auto is
not allowed. Strategy proofs cannot depend on case auto placeholders.

`--no-strategy-gen` reduces the generated strategy requirements. Passing a check
with that option does not certify the omitted solver rules.

## Inputs and dependencies

Checks use the actual package; original controller reports are not required.
Completed controller runs archive and remove the two generated TSV files and
`GENERATION_TOOL.json`, together with support-file receipts when present.
Shared session libraries are checked at their owning session; case-local helper
theories remain ordinary package inputs. To recheck such a package, add
`--input-source path/to/case.c` (or the strategy source) and any original
`--include` or generation options. The checker regenerates temporary metadata
and checks the published proofs without restoring files in the formal directory.
Changes to inputs, configuration, strategies, instances, or libraries require
revalidation. Relocated inputs must retain their recorded content identity.

The checker may use an internal temporary ROOT for goals or strict checks.
It does not change the package ROOT or register the case globally. A heap
containing unfinished case facts cannot replace a strict check.

## Functional tests

```text
python -B Isabelle/integration/production_inventory.py check
python -B Isabelle/integration/check_theory_names.py
python -B Isabelle/CPredInterface/tools/generate_interface.py --check
python -B Isabelle/CPredInterface/Tests/test_workflow.py
```

These checks complement kernel proofs. They do not prove the VC generator, a
concrete C ABI, or consistency of source assumptions. Zero oracle dependencies
also do not establish assumption consistency. See
[Representation conditions](REPRESENTATION_CONDITIONS.md).
