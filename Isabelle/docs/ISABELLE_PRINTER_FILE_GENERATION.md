# Generated Isabelle Files

This guide describes file responsibilities and templates. For command examples,
see [Quick start](QUICKSTART.md); for symbols and profiles, see the
[interface reference](ISABELLE_PRINTER_INTERFACE.md).

## Package layout

```text
case/
  ROOT
  case_lib.thy              optional definitions and library theorems
  header_program.thy        header-owned generated data, or a qualified import
  case_def.thy              program layout/CEnv when named types are present
  case_goal.thy
  case_proof_auto.thy
  case_proof_manual.thy
  case_goal_check.thy
  case_proof_lib.thy        optional proved helpers
  ISABELLE_GOALS.tsv        working metadata, removed after completion
  ISABELLE_FILES.tsv        working metadata, removed after completion
  GENERATION_TOOL.json      working metadata, removed after completion
  HEADER_OWNERSHIP.json     persistent generated-definition ownership receipt
```

The four VC theories, locally owned definition theories and ROOT share one
directory and session. A reused header theory is imported from its owning
session, never redeclared under a new nominal type identity.
Successful controller completion archives the three metadata files in the run's
reports, verifies the archive, and removes only those files. Pending packages
retain them. Cleanup failure is recoverable and cannot establish completion.
Source-only rechecks regenerate temporary metadata from the current C or strategy
source and original generation options, then check the published proofs.
The ownership receipt is retained. Replay regenerates definition theories and
compares their exact bytes instead of copying them into the native output as
unmanaged files; it does not rewrite the published proofs.
A normal Isabelle build needs only the formal sources and
their imports. Existing completed runs can use `cleanup-generated --run <run>`
to revalidate and clean their packages without rewriting historical reports.
Case-library implementations are supplied by the user or annotation owner and
imported when required.

Physical paths, session names, theory names, and constant names are separate.
Preserve witness leaf names and source order. Independent cases may share a
theory basename; a single import closure must be unambiguous.
`reserved_theory` is optional and normally unset.

## Goal file

Emit, in order:

1. The theory header and required imports.
2. A case-specific `named_theorems` collection for primary proofs.
3. An operations locale selecting the profile and explicit parameters.
4. All witness abbreviations in source order, with local notation enabled.
5. `VC_Correct` over the same operations and required rule/strategy interfaces.
6. One correctness field for each primary obligation.

A split goal records its parent. Each primary field requires a proof of its
complete witness, assembled from the selected split proofs when appropriate.

External terms are checked in the operations context through the shared prelude:

```isabelle
ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "store_int_pair"]\<close>
```

The check accepts declared constants and fixed context parameters, including
partial applications, and rejects undeclared free variables. The same parser
checks `Printing Isabelle Name` bindings. Definition validity and source-type
correspondence require their own interface proofs.

Witness formulas retain all quantifiers, premises, spatial structure, defaults, tags,
and instance parameters. An original goal and its processed alternative remain
a disjunction. Type parameters use `TYPE('a)` where needed; validity guards stay
at their source scope. Ordinary HOL connectives and assertion connectives are
not interchangeable.

The local bundle reuses notation already attached to the same operation,
including its context-specific precedence. Generated judgments and composite assertions use
explicit parentheses; notation binding is checked against the selected operations.

The following fragment belongs inside the operations locale:

```isabelle
abbreviation case_wit :: bool where
  "case_wit \<equiv> (\<forall>x::int. 0 \<le> x \<longrightarrow> 0 \<le> x + 1)"
```

Generate a case with the quick-start command to inspect complete storage and
array formulas for the current interface. Fixed profiles supply the case locale
and correctness contract with their storage operations. `CEnv` is selected
separately and must be the same in generated goals and proof contexts.

## Auto and manual files

Both import the goal and use a rules context with the same actual operations.
They initially contain `sorry` proof templates.

For example, in the appropriate insertion_sort proof context:

```isabelle
lemma proof_of_sortArray_safety_wit_1 [insertion_sort_goal_vc_proofs]:
  "vc.sortArray_safety_wit_1"
  sorry
```

Here `vc` is the operations interpretation. The case collection registers primary
proofs; split proofs and helpers are used within those proofs.

Keep statements, contexts, assumptions, registration, and auto/manual roles
unchanged when filling proof bodies. `_lib` supplies annotation-time definitions
and library theorems; one optional `_proof_lib` supplies additional proved helpers.
Neither may introduce unapproved assumptions or placeholders to discharge manual
obligations.

Workers edit assigned copies. The controller checks, merges, and publishes
accepted proof bodies and helpers.

## Check file

The check imports auto/manual proofs and interprets `VC_Correct` using the
registered collection. The checker validates each field's coverage and premises.

A schematic check for a 32-bit, big-endian case without external strategies is:

```isabelle
locale VC_Correctness = QCP32BE_Rules
begin
sublocale verified: case_goal.VC_Correct
  by unfold_locales
    (rule case_goal_vc_proofs)+
end
```

Replace `case_goal` and its proof collection with the generated case names.
Polymorphic cases retain their `TYPE` arguments; cases with external strategies
also assemble their registered strategy correctness facts.

The checker rejects missing fields, wrong instances, changed statements, or extra
proof assumptions. A check file exists even when its imported proofs contain
`sorry`; its presence is not completion evidence.

## ROOT and checks

A generated session uses `SimpleC_Printer_Interface` as parent and loads the
case theories. Required external sessions are declared explicitly; libraries
are loaded through imports. The generated ROOT is not added to global ROOTS.

Generated templates may contain `sorry`. Use [Validation](VALIDATION.md), not
ordinary build success, to select the completion criterion:

| Mode | Purpose |
| --- | --- |
| `goals` | Strictly type-check definitions and interfaces |
| `templates` | Load the complete unfinished package |
| `project` | Complete manual/helper/library/strategy proofs with registered auto trust |
| `strict` | Complete all obligations without placeholders or transitive oracles |

Goals and strict checks may use internal temporary ROOT files without changing
the package ROOT. An unfinished case heap cannot satisfy strict checking.

## Strategy packages

Strategy libraries are independent of cases. Each has goal, proof, and check
theories, its own collection/interface, and an independent session.
Correctness conditions come from rule checks, match patterns, and actions through
the shared `gen_rc` pipeline, not from an SMT result.

A program includes the full interfaces of all loaded external strategy files by
default. `--no-strategy-gen` omits this generation and automatic contract inclusion
while allowing the rules to execute. Required strategy proofs must be independent
of case auto placeholders, manual proofs, and `VC_Correct`.

## Regeneration

Generation uses temporary output and publishes only a complete package.
Unedited templates may update; edited proofs are preserved. Target changes report
a conflict and require proof review. Explicit backup-overwrite permits replacement.

Manifests record identities, primary/split roles, instances, files, and input
content. Current manifests are version 6 and record `FunAssertion.SL.model`,
effective source annotations, and parsed source/header dependencies. Per-case
TSV input is not used; library descriptions use version 2.
Header ownership rows have seven columns: kind, canonical C source path, source
SHA-256, architecture, endianness, qualified owner theory, and canonical parsed
header SHA-256. Missing or incompatible ownership data fails closed. Canonical
header rendering normalizes session qualifiers but retains the generated layout,
datatypes, predicates and support definitions; it detects macro-dependent layout
changes that a file hash alone cannot detect.

Unsupported input is diagnosed explicitly. The printer does not omit targets,
supply default mathematical implementations, or report unfinished proofs as complete.
