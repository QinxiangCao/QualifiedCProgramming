# Proper: Relation Preservation

Import `Proper_Support.Proper_Relations`.

`Proper R f` means `R f f`. `respectful RA RB f g` relates the results of
`f` and `g` on related inputs. The local `proper_relation_syntax` bundle
provides `RA ⇒ᵣ RB`, written `RA \<Rightarrow>\<^sub>r RB` in plain encoding.

`proper_rule` derives application rules. This does not install Rocq typeclass
search or a complete setoid-rewriting engine. See the
[notation reference](../docs/NOTATION.md).

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session Proper_Support_Tests
```

```sh
sh scripts/build-isabelle.sh build Proper_Support_Tests
```

Use `Proper_Support` to build only the library.
