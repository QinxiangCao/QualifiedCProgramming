# SetsClass: Sets and Relations

Import `SetsClass.Sets` or `SetsClass.Rels` as needed. Covers eight production
files from `Rocq/sets/`; the source `Test.v` is not a production theory.

| Interface | Purpose |
| --- | --- |
| `SETS_Core` | Ordinary set operations |
| `SETS_Index` | Union and intersection for a selected index type |
| `SETS_Aux` | Auxiliary types and logic for a selected `T0` |
| `SETS` | Interfaces needed to define general union and intersection |

Index types, auxiliary types, and operations remain independently selectable.
`general_union/general_intersect` use the selected auxiliary operations; this
is a per-type representation, not a first-class higher-kinded dictionary.

Binary closures use proved HOL correspondences. Accumulating relations have
type `state ⇒ accumulator ⇒ state ⇒ bool`; composition direction and laws belong
to the chosen instance.

`ListConn.X` is a fixed abstract relation on pairs of natural numbers with
natural-number list traces. `ListConn.msteps` is its accumulating reflexive
transitive closure; it does not accept a replacement closure operation.

Methods distinguish goal, `_in` fact, and `_three` relation forms. Fact methods
derive new facts rather than mutating outer Isar facts, and fail when the
requested structure cannot be unfolded. See [Notation](../docs/NOTATION.md).

Depends on HOL libraries, not AFP, Unifysl, or SimpleC.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session SetsClass_Tests
```

```sh
sh scripts/build-isabelle.sh build SetsClass_Tests
```

Use `SetsClass` to build only the library.
