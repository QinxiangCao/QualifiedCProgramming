# Unifysl

Parameterized object languages, proof systems, semantics, and separation
algebras.

| Directory | Contents |
| --- | --- |
| `GeneralLogic` | Languages, judgments, semantics, and Kripke models |
| `MinimumLogic` | Implication, proof systems, and soundness |
| `PropositionalLogic` | Propositional, intuitionistic, and classical logic |
| `ShallowQuantifierLogic` | Quantifiers for a fixed bound type |
| `MetaLogicInj` | Injection of HOL propositions |
| `SeparationLogic` | Separation algebras, connectives, models, and rules |
| `LogicGenerator/demo932` | `Interface` and `Facade` |
| `lib` | Types, relations, carriers, and registration support |

Import `Unifysl.Base`, `Unifysl.KripkeModel`, or other theories as needed.
`Unifysl.Interface/Facade` expose a selected logic combination, not every model.

Operations and laws remain parameterized; one carrier may have multiple
instances. Local notation refers to the selected instance, and exported constants
still have their operation parameters. See
[representation conditions](../docs/REPRESENTATION_CONDITIONS.md) for valid
Kripke carriers, soft families, and per-type quantification.

Uses HOL, HOL-Library, Eisbach, and shared Proper support.
Available notation is listed in [Notation](../docs/NOTATION.md).

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session Unifysl_Tests
```

```sh
sh scripts/build-isabelle.sh build Unifysl_Tests
```

Use `Unifysl` to build only the library.
