# Annotation Checklist

For a read-only audit use the Spec, Predicate, Function Contracts and applicable resource checks. Record each evidence layer as described in [specification review](spec-review.md).

This checklist checks artifact requirements from [the knowledge rules](spec-and-contract-knowledge.md); it adds no workflow stages or report fields.

The same annotation owner checks mathematical meaning and resources separately, then checks how the contract connects them. Check every item initially; after an edit, revisit changes and affected predicates, calls, and paths. Still run the tool checks required by the handoff. Record necessary conclusions in the existing `agent_output.md`, without additional review states, reports, or approval steps.

## Specification

- Signature, Preconditions, and Output were written first.
- The specification comes only from the problem, input/output formats, and sample notes needed to remove ambiguity.
- A unique output uses a functional form; multiple accepted outputs use a relational form.
- Natural-language Output, Rocq Spec, and C Ensure are equivalent.
- The specification remains valid for another reasonable implementation.
- The top-level specification contains no current loop, DP transition, scratch-table construction, or algorithm interpreter.
- Implicit problem objects are quantified directly in Spec.
- Pre retains the problem's input guarantees. Result predicates exclude input restrictions and implementation-safety conditions while retaining legal candidates, valid quantification domains, answer intervals, and output formats.
- New specifications, helpers, and annotations use Z, Zlength, Znth, sublist, and replace_Znth for logical integers, lengths, and indices without introducing nat / length / nth representations.

## Predicates

- Current dependencies, the canonical case library, and shared libraries were searched before adding a definition.
- Reused definitions have checked signatures, applicable conditions, and proof evidence. Examples or pending interfaces are not treated as proved results, and the trusted boundary was not expanded independently.
- Existing list, Forall, Permutation, monotonicity, sum, extrema, path, and array-resource interfaces are reused.
- Extrema use min_value_of_subset / max_value_of_subset from MaxMinLib, with no custom IsMinimum / IsMaximum. Necessary case predicates directly reuse those semantics, and empty-candidate branches follow the problem.
- Sums and enumeration use sum_range / sum / sum_set_R and Zrange without recursive redefinitions. Imports, argument types, Finite instances, and closed/half-open endpoints have been checked.
- Zero or more relation steps use clos_refl_trans from the current dependencies, without a synonymous recursive Reachable / execution chain or a fixed number of compositions standing in for closure.
- If the case has a struct holding a length, a capacity, and an element-buffer pointer, or an array of such structs, it uses Veci, Vecp, or VecpArray, with no hand-written synonymous vector predicate and no copy of vec_qcp.h; a needed new vector instance, include change, case table predicate that needs an opening rule, or segment that does not start at slot 0 was handed back to main.
- If the case has literals, clauses, CNF, satisfiability, or SAT/CDCL solver state, it reuses literal, clause, cnf, models, cnf_sat, cnf_unsat, and cdcl_view from CDCLLib, maps the C encoding to library literals through one decode function, and has no synonymous type or satisfaction relation. This applies to new specifications: an existing case's own encoding migrates only on explicit request, and an encoding that cannot be mapped to CDCLLib is handed back to main.
- Index-independent elementwise properties use Forall over the appropriate list or sublist. Corresponding elements use Forall2; genuinely position-dependent conditions retain valid index guards.
- Potentially negative Znth indices have a guard or valid domain matching the intended meaning. Negative indices are not treated as a general default mechanism; the first element of a nonempty list and the empty-list default are distinguished.
- One existing predicate family represents each kind of property throughout the case.
- There are no aliases of In, one range, one equality, or an input-condition bundle.
- Combinations of core predicates are used directly rather than placed behind successive synonymous wrappers.
- When a problem or cross-function interface needs a name, there is one case predicate and every other predicate refers to it directly.
- Every new predicate states clear mathematics, names a problem or interface concept or replaces repeated formulas, and has minimal parameters.
- The specification, helpers, and invariants refer to the same definition for the same property.
- Result, helper, and progress pure predicates and Records contain no spatial ownership, input-range bundles, or implementation-safety conditions; a different name does not hide the same range wrapper.
- Nontrivial or cross-function definitions have adjacent comments explaining parameters, corresponding objects, and applicable limits; reports do not copy formal definitions.

## Function Contracts

- Unfold pure predicates in Require, substitute array lengths, and locate each size bound. Check element ranges, quantified indices and cross-array endpoints separately. Justify duplicate constraints and verify whole-entry domain equivalence for authorized edits.

- Logical values in With, Require, and Ensure correspond to resources.
- Statement guarantees were inventoried first and mapped to active clauses. An omitted complete Pre call has an equivalent-expansion coverage record; its definition was not automatically changed. Logical binders do not capture or ambiguously shadow C names in the actual scope.
- Index bases, character codes, units, terminators and sentinels were checked under §6.2. Bridges preserve all legal inputs, order and old/new meaning, and every output connects to a real channel.
- Input ranges, element ranges, overflow, and execution-safety conditions are expanded directly.
- Require owns entry resources and Ensure accounts for their return, release, or transfer.
- The top-level function connects directly to the problem Spec.
- For callers branching on a result with distinct mathematical conclusions or resources, use top-level `||` with the actual return-value test, mathematical conclusion and resources in each branch. Check success/failure and null/non-null paths. Forwarding with identical resources may keep an overall relation; inspect sufficient exact-value equalities or direct scalar relations under §6.8. Record visibility in a real or minimal caller and distinguish static inspection from executed checks.
- The mathematical part of Ensure promises only required final properties, without copying input ranges, loop-control state, safety conditions, or intermediate construction. Required resources are returned separately.
- A helper promises only the abstract result used by its caller.
- Workspace contents become a public mathematical promise only when the caller depends on them.
- Relevant return paths under the active configuration and Require have been checked. Old/new state agrees with output channels, without missing necessary failure results or resource changes.
- Every actual load/store has matching ownership. Initialization and reclamation distinguish unknown values, uninitialized memory, and missing permissions, without duplicate owners or omitted resources.
- Pointers are classified as cells, buffers or address values. Each exit resource follows from preservation, writes or a callee contract. Written extents match actual counts, partial initialization does not claim whole-region full_shape, and unwritten contents are preserved as required. Two-dimensional interfaces follow current exports.
- Caller contracts agree with formal callee interfaces. Unresolved calls or missing interfaces are recorded explicitly, and the current case is not presented as complete module verification.

## Loop Invariants

- Every lexical loop has one Inv Assert.
- The plan gives one sentence of mathematical progress for every loop.
- The invariant contains only progress, next-step ranges, live resources, necessary read bindings, and @pre bridges.
- It initializes, is preserved, and connects loop exit to the next phase or Ensure.
- Function-entry conditions are not copied wholesale into every loop.
- Ranges needed downstream appear directly in annotations, outside progress predicates, following the specification's semantic boundary and the Forall rules.
- Length and interval facts supplied by array resources are not repeated.
- An @pre bridge is used only for an unchanged variable, and the current name is used afterward.
- An ordinary Assert supplies only state symbolic execution cannot determine and later verification needs.
- No ordinary Assert appears before a return or an Inv Assert.

## Plan and Retry

- function_specs gives one sentence for every C function contract.
- loop_invariants gives one sentence for every loop.
- new_predicates lists only predicates added by this case and explains why core interfaces are insufficient.
- The plan does not copy complete invariants, resources, or case-library definitions.
- The initial attempt keeps vc_comparisons empty.
- A retry compares proposition text in the old and current manuals directly.
- Each item records only the VC, annotation location, old gap, change, and result.
- Continue the current attempt while a result is unresolved; set ready only after all are resolved.

## Completion

- formal-case-lib-design passes.
- symexec passes.
- The active formal_case_lib check passes.
- Only symexec updates generated files.
- The proof manual was not edited and no proof was written in the annotation attempt.
- A successful agent_report.json contains only status: completed.
