# Isabelle Printer Interface

This reference is for printer and case-library implementers. For ordinary use,
see [Quick start](QUICKSTART.md). Generated-file responsibilities are described
in [File generation](ISABELLE_PRINTER_FILE_GENERATION.md).

## Components

The native `sac_c_parser` project provides:

| File | Responsibility |
| --- | --- |
| `SymExec/IsabellePrint/IsabelleOutput.c` | Source annotations, file layout, manifests, and regeneration protection |
| `SymExec/IsabellePrint/IsabelleSacPrinter.c` | Program expressions, assertions, and VCs |
| `SymExec/IsabellePrint/IsabelleStrategyPrinter.c` | Strategy patterns and correctness conditions |
| `SymExec/IsabellePrint/IsabelleRecordDefPrinter.c` | Header owners, record datatypes/predicates, parsed layout and program CEnv |
| `SymExec/Paras.c` | Command-line options and backend selection |

The QCP repository provides [CPredInterface](../CPredInterface/README.md),
public `scripts/generate-isabelle.*` and `scripts/check-isabelle-generated.*`
commands, and the Isabelle backend of the shared controller.
Generation prints the results of the shared Witness preparation and `gen_rc`
pipelines. Annotation authoring and proof completion belong to the agent workflow.

Generation manifests supply working identities and input records.
Successful controller completion archives and removes `ISABELLE_GOALS.tsv`,
`ISABELLE_FILES.tsv`, and `GENERATION_TOOL.json`. Source-only package checks
regenerate metadata in an isolated directory from `--input-source` and the
original generation options, compare published goals and classifications, and
check the actual published proofs. The temporary directory holds regenerated
metadata; the formal directory retains its published sources.
`cleanup-generated --run <run>` revalidates and cleans a completed run's package.

## Input and naming

Preserve the source file, function and witness identity, declaration order,
primary/split relationships, auto/manual classification, complete formulas,
quantifier scope, and actual operation instances.

Proof erasure preserves propositions while removing proof objects. For example,
a non-observable proof argument `PreH : P x` remains a logical premise of the
printed formula.

Physical directories, sessions, theories, and constants are distinct identities.
Resolve names in the actual import and operation context. Independent sessions
may share a theory basename; the actual import
closure must be unambiguous. Escape keywords, binders, Isabelle symbols, and
source bytes without capturing variables.

Conflicts within the actual import closure must be resolved by choosing distinct
theory file names.

## Generation entry points

`symexec` generates program VCs; `StrategyCheck` generates strategy conditions.

| Native option | Meaning |
| --- | --- |
| `--isabelle-output-dir <dir>` | Select Isabelle output and its directory |
| `--isabelle-session <name>` | Name the independent generated session |
| `--no-isabelle-gen` | Disable selected Isabelle output without falling back to Rocq |
| `--isabelle-explicit-types` | Print fully annotated reference expressions |
| `--arch 32\|64`, `--endian big\|little` | Choose width and endianness |
| `--gen-and-backup` | Deliberately back up and replace generated files |
| `--no-strategy-gen` | Omit generated strategy correctness requirements; rules may still execute |
| `--def-file-name <name>` | Explicit current-input definition theory name |
| `--isabelle-header-owner <header>=<Session.theory>@<sha256>` | Reuse a qualified header owner with its canonical parsed-definition fingerprint |

Selecting Isabelle disables default Rocq output. Conflicting explicit backend
requests fail before output. Rocq-specific `--CRules`, `--coq-logic-path`, and
`--program-path` are not Isabelle interfaces.

## Source annotations

Logical declarations retain the shared `Extern Coq` syntax. The following
annotations select Isabelle dependencies and name bindings:

```c
/*@ Import Isabelle imports case_lib "HOL-Library.Multiset" */
//@ Import Isabelle unbundle case_notation
/*@ Printing Isabelle Name predicate := case_lib.renamed_predicate */
```

Imports are collected in source order into theory headers. Bundles are enabled
locally in the generated operation and proof contexts. Name overrides can name
a type constructor or supply a parenthesized term application. These are the
accepted annotation forms. Duplicate identical declarations are
accepted; conflicts are errors. Name selection uses the Isabelle override, then
an existing Coq name mapping, then the builtin translation or original name.
Use imported external names directly. Add `Printing Isabelle Name` only for
a different target name, an actual ambiguity, or a required partial application
to genuine operation parameters. Storage profiles do not choose a program CEnv;
reusable record predicates retain their environment argument. Check that short names
resolve to the intended constants in the generated context.

The native backend and Isabelle checker validate the resulting terms. An unknown
external term cannot be accepted as a new free parameter. Source kind information
supplies type-constructor arities; dependent-value guards remain required.

Source annotations supply imports, bundles and name bindings. Generated manifests use version 6 and
record the effective annotations and parsed dependencies. Library descriptions
[SYMBOLS.json](../CPredInterface/config/SYMBOLS.json) and
[PROFILES.json](../CPredInterface/config/PROFILES.json) remain public interface
documentation.

Generated witnesses use abbreviations whose formulas expand when statements are read.
The checker validates the unapplied TYPE signature and the expanded proposition
separately. Proof files must match the generated contract and current format.

The TYPE signature is checked even when expansion erases an unused type
parameter. Obligation identities and registration are checked from declarations
and the manifest; `named_theorems` is compared as a proposition set because it
deduplicates equal propositions. Diagnostic snapshots include the source witness
statement, its unapplied type and its expanded proposition.

Case libraries contain actual definitions and proved theorems. Programs and
strategies can share a library imported through the strategy session. Inside
that session the same qualified annotation resolves to its local theory.
The controller stages local mathematical theories explicitly imported by C or
header annotations, including their transitive local imports, even when they
are not imported by the case `_lib`. It publishes these immutable copies and
their source records with the generated package. Proof artifacts, conflicting
copies and unsafe library commands are rejected.
Published library copies retain the original source identity for strategy input validation.
One optional `<case>_proof_lib.thy` holds additional proved helpers.
An unused default empty proof-library seed is not published. Additional imports,
notation, ML and other commands count as content even without helper lemmas.

## Formula notation

Generated operation and proof contexts enable `qcp_sac`, `qcp_typed_store`,
`qcp_c_notation`, and `qcp_integer_notation` locally. C notation reuses
`simplec_c_notation`. Examples include
`&(p # struct ''pair'' ->ₛ ''a'')`, `&(p # struct ''outer'' ->ₛ ''a'' .ₛ ''b'')`,
`sizeof(INT)`, and `sizeof(''alias'')`. The alias form retains `FET_alias`, not
`FET_struct`. Array sizes retain their recursive multiplication by length.

Integer program division prints `a \<div> b`, and truncating remainder prints
`a % b`. Strategy floor division retains `qcp_strategy_div`; it must not be
printed using the truncating quotient notation. Bit operations use `AND`, `OR`,
`XOR`, and `NOT`. Integer-exponent powers, signed shifts, and list indexing retain
their explicit interfaces where a standard operator would change the domain or
boundary behavior. List construction and concatenation use `#`, `[]`, and `@`.

Explicit external term bindings can receive an input-only local spelling matching
their source name. `Printer_External_Syntax` resolves all target terms before
installing any spelling, rejects unfixed external terms, and retains the exact
operation arguments. Core/reserved names and qualified source names keep their
explicit bindings. Manifests record the original targets and exact instances.

Consecutive universal variables share one quantifier, with an individually typed
binder such as `\<forall>(x::int) (y::int). ...`. In Isabelle, `\<forall>x y::int`
constrains only `y`; a pure-only `x` could otherwise become unintentionally
polymorphic. Type parameters, legality guards, and assertion quantifiers retain
their scopes. `--isabelle-explicit-types` also retains expression annotations.

## Profiles and contexts

| Profile | Width | Endianness | Model |
| --- | --- | --- | --- |
| `QCP32BE` | 32 | Big | `FunAssertion.SL` |
| `QCP32LE` | 32 | Little | `FunAssertion.SL` |
| `QCP64BE` | 64 | Big | `FunAssertion.SL` |
| `QCP64LE` | 64 | Little | `FunAssertion.SL` |

Each profile provides `<profile>_Operations` and `<profile>_Rules`.
Define VCs using operations without unrelated laws. Prove and assemble them
using the matching rule instance. Each of the four profiles fixes its architecture,
memory and endian operations; its public
operation and rule contexts have no parameters or law assumptions. Parameterized
`_Internal` interfaces support library proofs, not generated case parameters.

`CEnv env` independently selects layout and address operations. Its evaluator,
type computation and equivalences are definitions, not global contract axioms.
Without named-type definitions the printer selects the Rules' default CEnv;
otherwise it selects the generated program CEnv. A header's generic predicates
and layout locales do not globally choose that environment. The generated C
definition imports header-owned nominal datatypes and proves applicable layout
interpretations from frontend sizes, types and offsets. This does not establish
frontend ABI correctness. Other memory models require their own registration.

`sizeof_front_end_type`, `field_address`, `field_type` and `eval_addr_expr`
are total. Missing sizes use zero. A missing field retains its immediate base
and enclosing type, so an earlier, successful nested offset is preserved.
Use the corresponding `_opt` query to distinguish absence from offset zero;
`checked_*` additionally checks the selected ABI. Generated terms call
`sizeof_for_arch` and `field_address_for_arch` with the Rules width and
`qcp_selected_env`; pointer size is always the Rules width. `RecordLayout`
proves concrete sizes and offsets, but does not guard ordinary predicates
or add existential layout witnesses to goals or strategy rules.

The `_String` profile variants select `naive_C_Rules32.GlobalStrings` or
`naive_C_Rules64.GlobalStrings` and the corresponding missing-literal operation.
BE and LE share these operations at each architecture. Their five source laws
are axiomatized once per architecture, not once per endian profile. The source
contract forces an empty pool; this is not a concrete literal-pool implementation.
The generic `StringLibSig` still supports independently selected lawful pools.

`naive_C_Rules32/64` select BigEndian and `Snaive_C_Rules32/64` select
LittleEndian, matching the corresponding Rocq modules. Printer BE/LE profiles
select the same byte operations. Their literal-pool identities follow the
profile policy above. See [Representation conditions](REPRESENTATION_CONDITIONS.md).

## Core symbols

These are local call signatures. Locale-owned constants still take their
operation parameters outside the corresponding context. `A` below denotes the
selected model's assertion type.

| Role | Interface | Important detail |
| --- | --- | --- |
| Integers, naturals, Booleans | `int`, `nat`, `bool` | Preserve distinctions and source conversions |
| Lists, options, pairs | HOL types | Lists preserve order and multiplicity |
| List length | `Positional.Zlength xs` | Result is `int` |
| Indexed lookup | `Positional.Znth i xs d` | Explicit default; negative index converts to zero |
| List replacement | `Positional.replace_Znth i v xs` | Index, value, list |
| Truncating arithmetic | `Coqlib.zquot x y`, `Coqlib.zrem x y` | Not HOL floor `div/mod` |
| Bit truncation | `IntLib.signed_last_nbits x n`, `unsigned_last_nbits x n` | Value before bit count |
| Addresses | `Mem.addr`, `CNotation.addr` | Integer representation, not implicit word truncation |
| C tags | `CNotation.front_end_type` | Preserve the selected FET constructor |
| Address expressions | `CNotation.lvalue_expr`, `rvalue_expr` | Preserve LE/RE structure and operand order |
| Address evaluation | `eval_addr_expr_with_env env e`, or current `eval_addr_expr e` | Defined recursively from the selected CEnv |
| Size | `sizeof_front_end_type_with_env env ty`, or current `sizeof_front_end_type ty` | Uses the selected CEnv; storage architecture remains independent |
| Integer/pointer store | `CommonAssertion.DerivedPred_Operations.store_int/store_ptr` | Address before value |
| Uninitialized integer | `CommonAssertion.SimpleC_Store_Operations.undef_store_int` | No value argument |
| Bit-pattern store | `CommonAssertion.DerivedPred_Operations.poly_store` | Tag, address, integer bits |
| Typed store | Current `typed_poly_store` | Tag-specific payload and validity guard |
| Array | `ArrayLibCore.ArrayLib_Operations.full` | Address, length, element list |
| Missing array item | Same owner's `missing_i` | Address, index, lo, hi, list |

Source strategy `Inhabited A` instances become explicit `A`-typed default
parameters. `Znth` receives the selected value at the scope assigned by the Rocq
instance scheduler: defaults whose types are available in the outer rule scope
are outer parameters; defaults depending on a locally bound type remain local.
A right-hand default with an outer-scoped type is a rule parameter outside the
wand's assertion quantifiers. Different defaults on the same type remain independent. Binder kind
distinguishes default instances from ordinary source variables.
On an exact name collision, the generated default receives a fresh printed name.

`Interface.DerivedNamesSig` provides assertion `sepcon`, `wand`, `andp`, `orp`,
`impp`, `emp`, `truep`, `coq_prop`, `exp`, `allp`, and `derivable1`.
These are object-logic operations, not HOL Boolean connectives.
`emp` and `TT` are distinct; entailment is not equality. Bound types for assertion
quantifiers are fixed HOL types, with carrier guards when required.

General SetsClass and Rels operations retain their chosen instances and
accumulator arguments. `Proper_Relations.Proper` and `respectful` preserve the
actual relations; `proper_rule` gives a pointwise application rule, not global
Rocq typeclass search.

## Function specifications and dependent values

The function environment is indexed by complete signature and address.
`FunAssertion.SL.func_ptr_spec s f S` keeps the signature `s` explicit.
`HoareFun s P Q F` uses valid argument lists and tagged void/integer results.
`HoareExpr_raw/HoareExpr` retain arbitrary HOL result types and source frame
quantification; functions do not gain an extra universal frame-property assumption.

Recursive concrete specifications preserve parameter bindings, return sharing,
and nested callbacks. Abstract specifications require registered predicates.
Specification derivation preserves the original ALL/wand placement.

Tag-indexed stores use the source tag's value representation. For a variable
tag, retain tagged values and the matching carrier restriction at the original
universal, existential, or assertion quantifier. Fin/Vector consumers retain
index and length evidence. Do not add free VC assumptions to compensate for
missing representation proofs.

## Output syntax

Use the local `qcp_c_notation`, `qcp_sac`, and `qcp_typed_store` bundles.
Pure injection prints as `⌈P⌉ₚ`; variable addresses use `&(''name'')`.
Preserve nested field constructors, tags, and address computation rather than
flattening them into another lvalue form.

Keep types on public signatures, binders, `TYPE('a)` arguments, and ambiguous
expressions. Infer repeated variable/application types from established
signatures. Isolated overloaded numerals still need a type anchor; unknown
external signatures are not inferred from names. `--explicit-types` on the QCP
wrapper requests reference output.

Consecutive universal binders may share one quantifier without changing order
or scope. Do not move binders across premises, existentials, or assertion
quantifiers. Preserve ordinary versus spatial conjunction, implication versus
entailment, source defaults, and the original/processed-goal disjunction.

See [Notation](NOTATION.md) for plain symbol encodings and Rocq equivalents.

## Independent strategies

The shared pipeline is
`.strategies → StrategyLibRule → gen_rc → RamifiedCondition`.
Its conditions express the correctness of each rule's checks, matches and actions.
A strategy package has its own goal, proof, check, collection, correctness locale,
and session. Multiple cases may share a package or require several packages.
Task versions cover the native parsed-file manifest, the declared include
closure (including empty headers), imported libraries, profile, generator, and
public library inputs. Dependency discovery generates in a temporary directory.
A case may reuse a strategy task only
when its input version, actual dependencies, profile and published identity
match the case's current environment. Proof completion is checked separately.
`prepare-dependencies` resolves and validates the required tasks without
bypassing proof or overwrite checks.
Concurrent requests to prepare the same strategy task use a per-task process
lock. A waiting caller rechecks the current inputs and reuses completed
preparation. Proof acceptance and file protection apply to each task independently.

By default, a program requires the full interfaces of all loaded non-builtin
strategy files, independent of rule matches. `--no-strategy-gen` omits those
generated interfaces and checks, but does not certify the rules or stop their use.

Outer type polymorphism uses independent HOL type variables and necessary
`TYPE` arguments. A `polymorphic-rule-schema` proves the registered action for
arbitrary admissible type instantiations; it is not a first-class `ALL Type`
assertion. Inner type quantifiers cannot generally move across resource splits
or wand.

Strategy `/` follows Rocq `Z.div` through `qcp_strategy_div`; `%` follows `Z.rem`
through `zrem`. Non-integer defaults retain source bindings. Nested fields and
array sizeof recurse through the original structure. Colliding source default
names are rejected rather than silently merging distinct defaults.

Controller strategy paths follow the source owner:
`Isabelle/Verification/`, `Isabelle/stdlib/`, or the relevant example directory,
with a `Strategies/<name>/` subdirectory. Task ownership records are archived under
the run reports at completion. Reuse checks the archived identity and current
package digests; independent strategy checking establishes proof completion.

## Checks and limits

[Validation](VALIDATION.md) defines goals, templates, project, and strict modes.
Primary proofs register in a case-specific `named_theorems` collection; check
files assemble the correctness locale. The checker verifies complete statements,
assumptions, instances, and obligation coverage.
Never prove `VC_Correct` by assuming its own fields.

Edited proofs survive regeneration. Changed targets require review. Reuse a proof
only after its complete proposition and instances match the regenerated witness.
Unsupported nodes cause generation to fail with a specific diagnostic.

Missing application libraries and missing symbol registrations are separate
problems. General first-class type quantification, arbitrary dependent results,
and public `all_list` values require additional representations. Strings preserve
source bytes, not Unicode substitution or bytes already lost by the frontend.
Floating-point output follows source normalization, not full raw-bit preservation.
GlobalStrings retains its source-contract limitation. Default variable addresses remain unconstrained; generated program variable
addresses are nonzero but are not tied to a running C program.

These conditions are detailed in [Representation conditions](REPRESENTATION_CONDITIONS.md).
Generation and proof checking do not establish frontend or VC-generator correctness.
