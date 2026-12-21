# Representation Conditions

The libraries preserve source definitions and assumptions through explicit HOL
representations. A successful build or matching name is not, by itself, a
cross-kernel equivalence result.

## Types and valid values

HOL types are nonempty. Empty domains use an explicit carrier and restricted
quantifiers. Proof-carrying values retain data and validity conditions; erased
proofs must not be computationally observable.

| Interface | Required conditions |
| --- | --- |
| Kripke models | Per-model `Kworlds`, membership, and monotonicity; `rel_on/join_on/unit_on` observe valid elements |
| Soft dependent families | Valid indices, carrier membership, and encoding/decoding laws |
| `MonoEnsemble` | Subset of the valid carrier and upward closure |
| Fin and Vector | Index bounds, list lengths, and valid results |
| Shallow quantifiers | Separate instances for each bound HOL type; no general first-class type quantification |
| Function signatures | Exact argument-list length, tagged void/integer results, and signature-indexed environments |

A homogeneous pair does not represent arbitrary heterogeneous dependent
elimination. A list alone does not carry a Vector length proof.

## Operations and instances

Different operations on one carrier remain independently selectable. Local
notation must refer to the same operations as the definition and proof.
A locale's short names do not remove parameters from exported constants.

SetsClass provides indexed and auxiliary interfaces per type; `SETS` is not a
first-class higher-kinded value. BinaryTree keeps an abstract tree and explicit
key equality; its recursors are available per result type. Function, option,
product, monad, and relation constructions retain their actual instances.

## Values and arithmetic

| Interface | Semantics to preserve |
| --- | --- |
| Memory byte | Source integer representation, not automatic 8-bit truncation |
| Fixed-width integers | Word width, signed/unsigned ranges, and representation operations |
| Boolean storage | The source integer 0/1 encoding |
| Division | `zquot/zrem` truncate toward zero; HOL `div/mod` have different negative-input behavior |
| Lists | `Znth` converts a negative index to zero; `Znth_error` rejects it; defaults remain explicit |
| Updates and permutations | Update order, length behavior, and multiplicity |
| Floating point | Format, rounding, signed zeros, valid payloads, and range conditions |
| Orders and fixed points | The selected equivalence relation, not necessarily HOL equality |

Standard-library reuse requires the relevant correspondence. Deterministic
composition or a unique unit cannot replace a general separation algebra.

## SimpleC and generated formulas

- `addr_of_arrow_field_inv` is excluded because of the source-contract conflict.
  It must not be reintroduced through a rule, interpretation, or automation.
- The public `all_list` type and its two constructors have no HOL logical
  representation. Rename's typed-term ML list is internal automation data.
- CNotation's evaluator, type computation and expression equivalences are
  definitions parameterized by `c_env`. Named-type sizes, variable operations
  and field operations are data in that environment. Generated program
  environments use the frontend's parsed sizes and field offsets; layout
  interpretations require proofs from these definitions, not an additional
  `fixed_source_contract` axiom. Default Rules environments retain unconstrained
  variable/field operations and return `None` for named-type sizes. The
  checked interface rejects width mismatches and missing layouts rather than
  returning a zero size or the unchanged base address.
- GlobalStrings' source contract forces the relevant assertion family to be
  empty. It does not provide a usable concrete string pool.
  Each of `CRules32/64`, `naiver_C_Rules32/64`, `naive_C_Rules32/64` and
  `Snaive_C_Rules32/64` owns independent pool constants and carries the five
  source laws through `literal_pool_contract`. BE and LE printer profiles share the source naive
  pool and its contract at the same architecture.
  The generic `StringLibSig` retains explicit pool operations and requirements.
- Generated layout data is not a cross-kernel proof of the frontend ABI or a
  connection to concrete C execution. A header parsed under different macro
  contexts cannot be shared merely because its source hash matches: ownership
  checks also compare canonical parsed definitions. This check is an identity
  guard, not evidence that a strategy or program satisfies its specification.
- Printer floating-point literals follow source normalization; they do not
  preserve every original NaN payload or negative-zero bit pattern.
- Tag-indexed storage uses tagged values and validity guards at the original
  quantifier scope.
- Function specifications preserve complete signatures, a shared function
  environment, and quantification over frames. Invalid-input normalization
  cannot add observable behavior or new free VC assumptions.
- Polymorphic rule schemas are not first-class type-quantified assertions.
  Moving type quantifiers across resource splits, existentials, or wand is not
  a general equivalence.
- `naive_C_Rules32/64` bind BigEndian; `Snaive_C_Rules32/64` bind LittleEndian,
  matching Rocq. Printer profiles select the corresponding architecture and
  endian operations. Source modules retain their separate literal-pool identities.

## Proof status

`project` retains registered external-auto trust; `strict` rejects placeholders
and oracles throughout the required proof dependencies. The eight fixed source
literal-pool contracts remain imported axiom dependencies in either mode;
the old CNotation source-contract axiom has been removed. Neither mode proves the
VC generator or consistency of all source assumptions. See
[Validation](VALIDATION.md) and the [printer reference](ISABELLE_PRINTER_INTERFACE.md).
