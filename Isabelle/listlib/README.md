# ListLib

| Import | Contents |
| --- | --- |
| `ListLib.Positional` | Integer indices, defaults, and sublists |
| `ListLib.ListInductive` | List construction and decomposition |
| `ListLib.Length` | Length properties |
| `ListLib.Forall` | Elementwise and pairwise relations |
| `ListLib.NoDup` | Distinctness |
| `ListLib.Presuffix` | Prefixes, suffixes, and contiguous sublists |
| `ListLib.IndexedElements` | Indexed elements and subsequences |

These cover seven selected Rocq files.
`ListInductive` avoids a theory-name collision with HOL.

- `Znth i xs d` keeps its explicit default. Negative indices convert to zero;
  `Znth_error` instead rejects them.
- `sublist lo hi` takes through `hi`, then drops `lo`, using the source conversions.
- `NoDup` corresponds to `distinct`. Permutation preserves multiplicity.
- `is_sublist` is contiguous; `is_subsequence` permits skipped elements and uses
  strictly increasing valid index witnesses.

`presuffix_syntax` provides local notation. See [Notation](../docs/NOTATION.md).

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session ListLib_Tests
```

```sh
sh scripts/build-isabelle.sh build ListLib_Tests
```

Use `ListLib` to build only the library.
