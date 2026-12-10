# Generate and Check a Case

This guide generates a fresh bubble_sort proof template package.
Complete [installation](../INSTALL.md) first.
Run commands from the QCP repository root.

## Generate

Use a new output directory to preserve existing proofs:

```powershell
.\run-example-isabelle-windows.cmd --case LLM_bench/Algorithms/bubble_sort --output .tmp/bubble_sort
```

```sh
bash run-example-isabelle-linux.sh --case LLM_bench/Algorithms/bubble_sort --output .tmp/bubble_sort
```

These launchers forward arguments to `scripts/generate-isabelle.ps1` and
`scripts/generate-isabelle.sh`. They can be invoked from another working directory;
relative input and output paths are resolved from that directory.

Source imports and name bindings are written in the C/header annotations.
Registered inputs and support files are listed in
[config/cases.json](../CPredInterface/config/cases.json). Tools are selected from
`bin/windows/` or `bin/linux/`; `--binary-dir` selects another build.

## Output

| File | Purpose |
| --- | --- |
| `bubble_sort_lib.thy` | Copy of the registered case library |
| `bubble_sort_goal.thy` | Witness abbreviations and `VC_Correct` obligations |
| `bubble_sort_proof_auto.thy` | Externally handled obligations, initially using `sorry` |
| `bubble_sort_proof_manual.thy` | Obligations to prove |
| `bubble_sort_goal_check.thy` | Assembly of registered primary proofs |
| `ROOT` | Independent package session |
| `ISABELLE_GOALS.tsv`, `ISABELLE_FILES.tsv` | Working identities, roles, inputs, and file records; archived and removed after controller completion |

All theory files and ROOT share one directory and session. Libraries are provided
only when required. Additional proved helpers may use one optional
`<case>_proof_lib.thy`.

## Check goals and templates

```powershell
.\scripts\check-isabelle-generated.ps1 .tmp/bubble_sort --mode goals
.\scripts\check-isabelle-generated.ps1 .tmp/bubble_sort --mode templates
```

```sh
sh scripts/check-isabelle-generated.sh .tmp/bubble_sort --mode goals
sh scripts/check-isabelle-generated.sh .tmp/bubble_sort --mode templates
```

`goals` checks witness formulas and the obligation interface. `templates` loads all
files, including unfinished proofs. Neither mode establishes proof completion.

## Prove and validate

Replace manual proof bodies without changing statements, contexts, or
registration. Once manual obligations, libraries, helpers, and required strategies
are proved, run `--mode project`. This mode retains registered external-auto trust.

Use `--mode strict` to prove auto obligations as well and reject placeholders or
oracles throughout the dependencies. See [Validation](VALIDATION.md).

The [existing insertion_sort example](../examples/LLM_bench/Algorithms/insertion_sort/README.md)
illustrates proof organization; proofs are not automatically copied to new templates.

## Custom input and regeneration

Replace the angle-bracket arguments in this command template:

```text
python scripts/generate-isabelle.py --input <case.c> --session <name> --include <headers> --output <new-directory>
```

Use `--arch 32|64` and `--endian big|little` as needed. Regeneration preserves
edited proofs and reports target changes; `--backup-overwrite` deliberately
permits backed-up replacement.

All loaded non-builtin strategy libraries contribute correctness obligations by
default, not only rules that matched. `--no-strategy-gen` omits those requirements;
it does not certify the omitted rules.

For annotation, grouped proofs, and controlled publication, use the
[agent workflow](../../.agents/docs/isabelle-backend.md).

Named shortcuts are listed in `config/cases.json`; unavailable shortcuts are
reported explicitly. The custom-input command and agent workflow use source
annotations directly.
