# Library Integration Tests

`Library_Integration_Tests` combines public imports to detect cross-library
issues: theory-name collisions, missing production ancestors, and transitive
oracle dependencies. Its parent session is `SimpleC_SL`.

`PRODUCTION_THEORIES.json` is derived from active ROOT/import relationships,
including branches absent from aggregate theories.

From the QCP repository root:

```powershell
python -B Isabelle/integration/production_inventory.py check
python -B Isabelle/integration/check_theory_names.py
.\scripts\build-isabelle.ps1 -Session Library_Integration_Tests
```

```sh
python3 -B Isabelle/integration/production_inventory.py check
python3 -B Isabelle/integration/check_theory_names.py
sh scripts/build-isabelle.sh build Library_Integration_Tests
```

Use `production_inventory.py generate` only after an intentional scope/import
change, then check the result. Functional tests and zero-oracle checks do not
establish source-assumption consistency; see [Validation](../docs/VALIDATION.md).
