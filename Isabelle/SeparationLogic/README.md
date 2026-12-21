# SimpleC Separation Logic

C assertions, storage, arrays, state-transition systems, graph storage, and
function specifications. Imports use `SimpleC_SL.<theory>`. This session also
contains [CoreLang types](../CoreLang/README.md), but no C frontend or VC generator.

| Interfaces | Contents |
| --- | --- |
| `Mem`, `IntLib`, `CArch`, `FloatLib`, `CNotation` | Memory, values, architecture, endianness, and expressions |
| `CommonAssertion`, `Assertion`, `ConAssertion` | Shared, sequential, and concurrent assertions |
| `FunAssertion` | Shared function environments and Hoare/frame reasoning |
| `StoreAux` | Abstract storage properties |
| Array Core theories and instances | One-/multi-dimensional and pointer arrays |
| `GraphLibCore`, `SL_GraphLib` | Graph-matrix storage |
| `MapLib`, `StringLib` | Maps and string storage |
| `CriticalSTS`, `NestedCriticalSTS` | Critical-section state interfaces |
| `SimpleCSeparationLogic` | Rule combinations |

Printer users select a [CPredInterface](../CPredInterface/README.md) profile.
AFP floating-point representation proofs are provided by the independent
[IEEE support session](Support/ieee_support/README.md).
All four profiles use `FunAssertion.SL` with complete-signature/address indexing.
CNotation's size and field operations use the selected program environment. Generic architecture,
memory and endian instances remain selectable. Source-named Snaive uses
BigEndian; printer LE profiles bind LittleEndian independently.

The local C-expression notation accepts both `&(name)` for a string variable
name and `&(expression)` for an lvalue. Operand types select the translation;
checked formulas use the existing address operations. These input translations
use the operations' ordinary term display.

Generic storage signatures retain nine selectable operations: three architecture
values, four memory operations, and the two source endian operations. Element
array interfaces also take `sizeA`, `cell`, and `undef_cell`; `StringLibSig`
also takes its two literal-pool operations. Addressing is defined by the array
library; an element cell describes storage at an exact address.
Parameterized calculation and proof implementations use `_Internal` names;
the public interfaces select their fixed and derived operations without copying
the algorithms. Independent element carrier aliases, string conversions and
graph layout types keep their public names.

## Conditions

- `addr_of_arrow_field_inv` is excluded; no rule may reintroduce it.
- The old fixed CNotation contract has been removed. Checked lookups require
  the environment's pointer width to agree with the selected architecture.
  To use a size or address in a formula, prove the lookup returns `Some` of
  that value. The default environment has no named-type sizes.
- Public `all_list` and its constructors have a logical representation gap;
  Rename's ML worklist is internal automation data.
- Public methods support registered behavior, not complete Ltac compatibility.
- GlobalStrings does not implement a nonempty concrete string pool.
  `CRules32/64`, `naiver_C_Rules32/64`, `naive_C_Rules32/64` and
  `Snaive_C_Rules32/64` own independent fixed pool constants and axiomatized source contracts
  of five laws each. Generic `StringLibSig` still accepts other lawful pools.
- STS carriers may be empty; state, token, and instance guards remain separate.
- Nonempty HOL types, fixed widths, dependent-value guards, and Vector lengths
  remain part of the representation.

See [Representation conditions](../docs/REPRESENTATION_CONDITIONS.md) and
[Notation](../docs/NOTATION.md). Dependencies include AUXLib, Unifysl, MonadLib,
Common, CompCert_Lib, Proper support, and IEEE support.

## Build

From the QCP repository root:

```powershell
.\scripts\build-isabelle.ps1 -Session SimpleC_SL_Tests
```

```sh
sh scripts/build-isabelle.sh build SimpleC_SL_Tests
```

Use `SimpleC_SL` to build only the library.
