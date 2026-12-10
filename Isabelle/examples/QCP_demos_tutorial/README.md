# Tutorial Examples

## Given annotations

| Case | C input | Third function's postcondition | Package status |
| --- | --- | --- | --- |
| `given_mark` | [given_mark.c](../../../QCP_examples/QCP_demos_tutorial/given_mark.c) | `Ensure emp` | Pending generation |
| [given_mark_strong](given_mark_strong/) | [given_mark_strong.c](../../../QCP_examples/QCP_demos_tutorial/given_mark_strong.c) | Sum of the two shifted values, with exponents at least 2 | Project proofs complete, with external-auto trust |

The two source inputs use the same C function names and independent specifications.
`given_mark_strong` provides manual proofs and helpers in its own session.

Both are registered in `Isabelle/CPredInterface/config/cases.json`.
A proof for one specification is not automatically a proof for the other.
Use [Validation](../../docs/VALIDATION.md) to check the current package and
[Quick start](../../docs/QUICKSTART.md) to regenerate.
