# Specification and Function-Contract Knowledge Rules

This document defines knowledge requirements for Rocq specifications, QCP function contracts, and intermediate annotations. It adds no procedural requirements beyond the existing workflow, which remains authoritative for execution order and write boundaries.

The rules distinguish three layers:

- `Pre` / `Spec` and case-level helpers describe the problem's mathematics;
- `Require` / `Ensure` connect that meaning to C parameters, pre-state / post-state, and ownership;
- `Assert` / `Inv Assert` describe intermediate program points without changing the top-level input/output relation.

## 0. Separate Mathematics, Premise Ranges, and Spatial Resources

A predicate for a final result, a helper's abstract result, or mathematical loop progress contains only that mathematics. It contains no memory ownership, input-value restrictions, capacities, machine-integer bounds, overflow conditions, or access-safety conditions. The same boundary applies to predicates with multiple fields and to `Record` definitions.

- State the problem's input ranges and guarantees explicitly in `Pre` premises and expose them in C `Require` as specified in §5. State additional implementation-safety conditions directly in `Require`.
- At intermediate points, retain only ranges needed by later execution or proof, directly in `Inv Assert` / a necessary `Assert`. Do not put them in a progress predicate or copy all entry conditions.
- Express ownership separately in contracts and assertions with existing spatial predicates. Mathematical result predicates do not return resources.
- Do not hide a collection of ranges behind `InputValid`, `InputValues`, `InputBound`, `SizeSafe`, or another aggregate predicate, or move the same collection into a result or progress predicate.

The conditions separated out here are **input restrictions and implementation-safety conditions**. Legal candidate sets, valid quantification domains, intervals needed to define the answer, and output-format requirements remain part of the problem's mathematics. For example, a maximum over `[lo, hi)` may still use the extrema library over `sublist lo hi l`; a mathematical object that reads with `Znth` still needs a valid domain. `Pre` describes legal inputs and `Spec` describes correct outputs; do not combine them into one result predicate.

## 1. Types and Encodings

### 1.1 Use `Z` and Z-indexed list interfaces

Use `Z`, `Zlength`, `Znth`, `sublist`, and `replace_Znth` for logical integers, lengths, and indices in new specifications, helpers, and annotations. Do not introduce a parallel representation using `nat`, `length`, `nth`, or `nat` subtraction. Reusing a library whose internals use `nat` does not introduce a new case-level model.

### 1.2 Characters are decimal source-character codes

Represent character sequences as `list Z` and two-dimensional character grids as `list (list Z)`. Do not use `ascii`, `list ascii`, `%char`, `ascii_dec`, `nat_of_ascii`, `ascii_of_nat`, or a `CharCode` wrapper.

The input format, not the visual appearance of a character, determines its representation:

| input format | representation |
|---|---|
| a string `s` on one line | source-character codes, such as `'0' = 48` and `'1' = 49` |
| `n` integers on one line | numeric `Z`, such as `0` and `1` |

Digits in strings remain character codes. Do not privately recode `'0'` / `'1'` as `0` / `1`, or symbols such as `S` / `F` and `<` / `=` / `>` as a private alphabet. Write the real codes directly and optionally explain them in a comment, for example `S = 83`, `F = 70`, and `< = 60`; do not add aliases such as `ch_zero` or `ch_one`. Apply the same rule to character-valued outputs.

### 1.3 Numeric 0/1 data does not become `bool`

A flag, digit, matrix entry, or state supplied by the problem as an integer remains `Z`. Use `bool` only when the statement itself defines a Boolean semantic object or operation, and then use Boolean operations such as `xorb`, `negb`, and `Bool.eqb` rather than simulating them with integer addition followed by `mod 2`.

A two-way printed verdict such as `YES` / `NO` follows the statement's convention; absent another convention, use `out : Z` with `1` for positive and `0` for negative. Preserve a named sentinel such as `-1`. A result described as “a length or `-1`” remains one `Z` with a disjunction over its branches; do not introduce `bool` or an `Inductive` that merely wraps an ordinary value.

### 1.4 `Inductive` types and collection representations

Do not introduce an `Inductive` for an input alphabet, operation chain, reachability relation, or ordinary-value wrapper. Consider a minimal output-only datatype only when output alternatives carry genuinely different payload shapes and no existing sentinel, `option`, or `sum` states them clearly; prefer an existing type.

Use `list` for intrinsically ordered sequences. Represent a subset, selection, or other unordered choice as a set predicate `A -> Prop`, using `#` / `sum` for cardinality or aggregation. Do not model an unordered collection as `list Z` plus `NoDup`.

## 2. Arithmetic and Library Interfaces

### 2.1 Use `mod` only for genuine residue or wrap-around semantics

Write divisibility as `(d | n)`, non-divisibility as `~ (d | n)`, and parity as `(2 | n)` or `exists k, n = 2 * k` / `n = 2 * k + 1`. A circular-opposition condition that can be stated directly as `a + n / 2 = b \/ b + n / 2 = a` does not need `mod` either. Use `mod` only when the problem contract genuinely concerns a residue class or wrap-around and no more direct relation expresses it. Parenthesize `(d | n)` inside `/\` or `\/` chains.

### 2.2 Reuse extrema, monotonicity, quantification, sums, and reachability

- Minima and maxima must use `min_value_of_subset` / `max_value_of_subset` from the repository's `MaxMinLib`. Do not hand-roll `IsMinimum` / `IsMaximum`, another synonymous definition, or an extremum synthesized through a classical-choice API. When a problem or cross-function interface needs a name, retain one case predicate that directly reuses the library semantics. Include the statement's sentinel / `NO` branch when the candidate set may be empty; an extremum over an empty set by itself makes `Spec` unsatisfiable.
- Do not hand-roll all-pairs or adjacent-`Znth` monotonicity, and do not introduce stdlib `Sorted` as a synonymous interface. Use the canonical family already selected by the current dependency. Use `mono_inc` / `mono_nondec` / `mono_dec` / `mono_noninc` when that family is available; retain an annotation-facing library's established `increasing` / `decreasing` family when it is already fixed. Do not mix synonymous families within one case.
- Elementwise properties independent of the index must use `Forall`: write `Forall P l` for `forall i, 0 <= i < Zlength l -> P (Znth i l d)`, or `Forall P (sublist lo hi l)` for a valid segment. Use `Forall2` for corresponding positions, `Permutation` for rearrangement, and `In` for membership. A condition that genuinely depends on indices, such as `p_i < i` or a relation across indices, retains indexed quantification with a valid domain; do not weaken it to a value-only `Forall`.
- Sums and range enumerations must reuse `sum_range` / `sum` / `sum_set_R` and `Zrange`, selected for the objects and value types involved. Do not recursively redefine list sums or range enumerations in a case. A complex mathematical concept may have one name, but its body still calls these interfaces directly. Reuse `map` and `fold_left` / `fold_right` for state folds; use existing one-step relations, `Rels.id`, and relation composition for partial or relational transitions.
- Zero or more relation steps must use `clos_refl_trans` from the current dependencies. Do not recursively define a synonymous `Reachable`, execution chain, or closure. Use `valid_vpath` / `reachable` with the instance matching the vertex type for graph paths, adding `NoDup` for a simple path. A finite number of relation compositions describes only those finite steps and cannot replace reflexive-transitive closure.

The current repository interfaces are listed below. Confirm their imports, argument types, and instances in the selected dependencies; do not copy library definitions:

| Purpose | Module and call shape |
|---|---|
| Integer extrema | `MaxMinLib.MaxMin`: `min_value_of_subset Z.le candidates measure result` / `max_value_of_subset Z.le candidates measure result`; use `fun v : Z => v` as the measure when candidates are integer answers |
| List sum | `AUXLib.ListLib`: `sum l`; qualify it as `AUXLib.ListLib.sum` when finite-set sum is also imported |
| Integer-valued finite-set sum | `SumLib.Sum` (umbrella import `SumLib.SumLib`): `sum P f`, requiring `Finite P`; qualify it as `SumLib.Sum.sum` when needed |
| Closed-interval sum and real-valued finite-set sum | `SimpleC.EE.LLM_bench.Codeforces.SpecHelpers`: `sum_range a b f` sums over `[a, b]`; `sum_set_R P f` requires `Finite P` and `f : A -> R` |
| Range enumeration | `SumLib.ZRange`: `Zrange lo hi` enumerates `[lo, hi)`; use `Zrange a (b + 1)` for the closed interval `[a, b]` |
| Reflexive-transitive closure | `SetsClass.RelsDomain`: `SetsClass.RelsDomain.clos_refl_trans step`; confirm relation instances and distinguish it from the standard library's namesake |
| Growable vectors and arrays of them | `vec_qcp_lib` (C side `#include "vec_qcp.h"`): `Veci::rep(v, l)`, `Veci::rep_ptr(v, p, l)`, `Veci::shell(v)`, likewise `Vecp::`, and `VecpArray::full` / `missing_i` / `missing2` / `undef_seg` for arrays of `vecp_t`; the capacity stays hidden. Another vector struct needs a new `DynVec` instance from main |
| Literals, clauses, CNF, and SAT verdicts | `CDCLLib.sat_shared_lib` (`CDCLLib.cdcl_shared_lib` adds the solver state `cdcl_view`): `models rho F`, `cnf_sat n F`, `cnf_unsat n F`, `cnf_wf n F`, `clause_satisfied rho c`, `entails_clause F c`, `cnf_with_units F A`; variables are 0-based |

`sum_range` includes the right endpoint; `Zrange` excludes it. For an indexed sum over `[lo, hi)`, use `sum_range lo (hi - 1) f` or `SumLib.Sum.sum (fun i : Z => lo <= i < hi) f`. Do not mix the signatures of list `sum l` and finite-set `sum P f`.

### 2.3 Do not retain `Zrange` solely as index scaffolding

`Zrange lo hi` denotes the half-open interval `[lo, hi)`: `Zrange 0 n` is `0 .. n-1`, and `Zrange 1 (n+1)` is `1 .. n`. Do not wrap it in an identity or shift `map` when a shifted range or direct list operation states the same value:

| redundant expression | direct expression |
|---|---|
| `map (fun i => i + k) (Zrange 0 n)` | `Zrange k (n + k)` |
| `map (fun i => i) (Zrange 0 n)` | `Zrange 0 n` |
| `map (fun i => f (Znth i a 0)) (Zrange 0 (Zlength a))` | `map f a` |
| compute from the same index in `a` and `b` | `map` over `combine a b` |

Retain range enumeration only when `i` also participates in a shifted read, index arithmetic, or an index predicate.

### 2.4 Finite-set expressions must actually elaborate

Every `#P` and `sum P f` must obtain a real `Finite P` instance. Preserve predicate shapes recognized by the library and use an existing module that supplies the instance. A mathematically finite expression that Rocq cannot elaborate is not a deliverable specification.

### 2.5 A negative `Znth` index maps to index zero

`Znth n l d` indexes through `Z.to_nat n`; a negative number maps to `0`. Thus `Znth (-1) l d` returns the first element of a nonempty list and returns `d` for an empty list. Negative indices are not a general out-of-bounds default mechanism: `Znth (-1) [7; 9] 42 = 7`, whereas `Znth (-1) [] 42 = 42`. Judge safety from whether the enclosing precondition or quantifier admits a negative index, not merely from the presence of subtraction in the expression.

If the context can make the index negative, guard the read or tighten the quantified range. If the context already proves non-negativity, do not add a redundant guard. For example:

```coq
(* At i = 0, i - 1 is negative and incorrectly aliases the first element. *)
forall i, 0 <= i < Zlength l -> P (Znth (i - 1) l 0)

(* Guard the read. *)
forall i, 0 <= i < Zlength l ->
  P (if 0 <=? i - 1 then Znth (i - 1) l 0 else 0)

(* Or exclude the boundary value that is not needed. *)
forall i, 1 <= i < Zlength l -> P (Znth (i - 1) l 0)
```

## 3. Definition Hygiene

### 3.1 Remove names with no semantic increment

Do not retain:

- a trivial type alias such as `Definition Answer : Type := Z`;
- an alias of an existing predicate such as `Definition Occurs a x := In x a`;
- a bare range wrapper such as an `OnCircle` that only states `1 <= x <= n`;
- a helper that recomputes a value already bound by `Spec`;
- an opaque gadget such as sign multiplication in place of direct result branches;
- an identity bridge that merely renames `Pre` / `Spec` as `ReturnedResult` while preserving the same arguments in the same order.

A representation bridge is useful only when it performs actual decoding or encoding, a type or layout conversion, tag or sentinel interpretation, composite reconstruction, or pre-state / post-state selection. When removing an identity or unused bridge, also remove its transitively unused declaration, import, and mapping entry. Do not modify a frozen `Pre` or `Spec` as part of that cleanup.

### 3.2 Do not immediately apply a lambda

Do not place a lambda in head position and immediately apply it; call the target function directly. If the lambda only provides a type ascription, put the type on the definition's arguments. A lambda passed as a higher-order argument, such as the measure `fun x => x`, is fine.

```coq
(* Do not write this. *)
Definition D (x : Z) : Prop := (fun Q : Z -> Prop => Q x) P.

(* Write this directly. *)
Definition D (x : Z) : Prop := P x.
```

### 3.3 Do not force several concepts into one definition

Removing wrappers does not mean inlining everything into one giant term. Split a definition when any of the following holds:

- the same nontrivial subexpression occurs twice;
- one body mixes a validity condition with a measure;
- an inner `exists` has a witness with its own group of conditions;
- the statement already gives the concept a clear name.

For example, separate `StreetWalk ... path` from `WalkLength path`, then write `exists path, StreetWalk ... path /\ v = WalkLength path`. A concept of the form `v = expression` should be a value-producing function rather than a `Prop` that merely wraps the equality.

A helper should name a problem concept, a cross-function interface, or a repeated nontrivial formula. As a reading test, if a definition takes three sentences to explain, it usually contains three concepts.

## 4. Faithfulness to the Problem

### 4.1 Do not replace the problem with a derived characterization

Do not use a closed form, solved case split, or simplification whose equivalence first needs to be proved as the specification. Quantify over the statement's objects directly. Bind an implicit background quantity with `exists` and its defining properties rather than replacing it with a computed formula.

### 4.2 Preserve indices, order, and correspondence

- Keep an indexed bound such as `p_i < i` indexed; a value-only bound is not the same specification.
- Do not collapse a common prefix, walk, operation order, or corresponding-position constraint into unordered membership or set intersection.
- When inputs and outputs are ordered sequences, do not lose order or duplicate information merely to use a set interface.

### 4.3 Cover every output branch and preserve totality

Every branch of `output_format` must appear in `Spec`. For every input satisfying `Pre`, at least one output must satisfy `Spec`, including `-1`, `NO`, an empty output, or another exceptional branch named by the statement. When a candidate set may be empty, an extremum branch alone is insufficient.

### 4.4 `Pre` contains every single-case guarantee from the statement

`Pre` must not admit an input excluded by the problem. In addition to scalar and element ranges, retain relationships that single-value ranges cannot detect, including:

- two strings being different or having equal lengths;
- distinct points, edges, or keys;
- a guarantee that a solution exists;
- size, shape, or consistency relationships among parameters.

Test this against output totality in reverse: if a degenerate input satisfies the current `Pre` but lets `Spec` accept an output forbidden by the output format, a condition is missing. For example, omitting `s <> t` may make an empty operation sequence valid even though the statement requires `1 <= m`.

A bound on the number of test cases or a sum over all test cases constrains an outer driver rather than one solver call and need not be forced into a single-case `Pre`. Do not silently discard any other statement guarantee.

## 5. Range Visibility in `Require`

State input ranges and execution-safety conditions directly in `Require`. The mathematical part of `Ensure` promises only the required result and returns resources separately, as detailed in §6.5. `Ensure` is not an exception permitting auxiliary ranges or intermediate state inside a result predicate.

### 5.1 Give every scalar parameter an explicit range

For every simple input scalar in the C signature, especially `n`, `m`, `k`, row or column counts, and capacities, state the bounds supplied by the problem directly in `Require`. Do not rely only on an opaque `Pre` call or a spatial predicate.

None of the following substitutes for a scalar bound:

- `k == Zlength(cold_costs)` relates a scalar to a list but bounds neither one;
- an extent in `Int64Array::full(cold, k + 1, l)` describes a resource length but not the problem's range;
- derivability from other clauses does not explicitly carry the statement's guarantee. If the statement gives `1 <= k <= K`, write both sides directly.

Also state implementation-specific overflow, representability, and access-safety conditions directly in `Require`, but do not promote an implementation convenience into a problem-domain condition in `Pre`.

### 5.2 Use `Forall` for an index-independent element domain

When the element domain of an input or input-output array or buffer is independent of position, use `Forall` directly in `Pre` and `Require`. In Rocq, write `Forall (fun v : Z => lower <= v <= upper) values`. In C annotation, directly use two partially applied existing relations:

```c
Forall(Z::le(lower), values) &&
Forall(Z::ge(upper), values)
```

Declare the referenced `Forall`, `Z::le`, and `Z::ge` in `Extern Coq` and supply their libraries through the existing import rules. Do not introduce an aggregate predicate for these two bounds. If `values` also contains a capacity tail, state the range only over the actual input segment `sublist 0 logical_extent values`, retaining necessary extent conditions.

A length equation, capacity bound, or spatial predicate such as `TArray::full` does not itself state an element range. Use nested `Forall` for uniform cell ranges in a two-dimensional object; guard row and column indices only for conditions that genuinely depend on their positions.

Use `Forall2` for corresponding elements of two lists. A condition involving positions, relationships across indices, prefixes, aggregate equations, or structure may remain in the complete `Pre` or an existing problem predicate instead of being forced into a simple per-element interval. For example, a recurrence among `partial[i + 1]`, `partial[i]`, and `years[a - 1 + i]` is not a simple element range; its quantification still needs valid index guards.

Do not add `InputValid`, `InputValues`, `InputBound`, or `SizeSafe` merely to hide simple ranges. Direct ranges and a retained complete `Pre` may coexist: the former gives the QCP contract visibility, while the latter preserves unexpanded cross-argument and structural semantics. Restating a clause in `Require` never licenses deleting or weakening the Rocq `Pre`; a user-provided `Pre` remains subject to the freeze rule.

For each scalar bound, unfold the entry predicates and substitute the lengths supplied by spatial predicates. Identify the declaration responsible for the bound. In new or authorized contract edits, put simple size bounds in `Require` and keep element domains and cross-array relations in the relevant predicates. If a bound stays in two places, name the independent caller or verification step requiring both. Compare the accepted domain of the complete entry contract before and after editing. Check quantified indices and cross-array endpoints separately: `0 <= i < m` permits reading interval i, but its right endpoint must still be `< n`.

### 5.3 A statement constraint cannot disappear merely because `Pre` omitted it

The final semantics of `Pre` and `Require` together must carry every guarantee for one invocation: scalar bounds, array lengths, element domains, and cross-argument relations. Do not infer completeness backward from an existing `Pre`; a condition never written into `Pre` cannot be recovered automatically by expanding it.

Inventory guarantees from the statement first, then map each to an active `Require` or `Pre` clause. Check every input scalar in the C signature. Record why a test-count or cross-test total applies only to the outer driver. Comments and coverage notes provide provenance; they are not active constraints.

In a new contract or an authorized annotation edit, omit a redundant `Pre(...)` call only when every conjunct has an equivalent expansion in `Require`. Preserve variables, quantifiers, guards, encodings and pre-state meaning, recording the corresponding locations. Keep the complete call when structural clauses remain unexpanded. Omitting a call does not authorize changing its definition: do not automatically comment out Rocq/Lean `Pre` clauses or replace the body with `True`. Separately authorized definition changes require checking independent callers and dependent theorems, the accepted domains of all affected entries and their relevant backends, rather than only the current solver's combined conditions.

## 6. Semantic Connections in a QCP Contract

### 6.1 `Spec` reads pre-state inputs

Even when C mutates or reuses an input buffer, decode the logical input passed to `Spec` from pre-state contents. A post-state list describes an output or returned resource and must not silently replace the problem input.

### 6.2 A representation bridge does not compute the answer

A contract-level bridge handles representation only: layout, tags, sentinels, old/new state, or composite reconstruction. It does not contain a solver formula or restate how the answer is computed. This kind of representation bridge is distinct from an assertion-level value bridge such as `n == n@pre`.

For each connection between C storage and a logical value, check its source, units and encoding: zero- or one-based physical indices and problem labels, character codes versus numeric digits, whether a length includes the terminating zero, and whether a sentinel overlaps valid values. Derive offsets from actual accesses and both conventions; seeing `j + 1` alone does not justify shifting a logical result. Connect matching conventions directly without a synonymous bridge.

When conversion is needed, check that the bridge interprets the entire admitted input domain and preserves order, length, tags, sentinels and old/new correspondence. Check return values and output arrays separately; do not define conversion only for successful or nonempty cases. Use small boundary inputs for first/last elements, empty outputs and exceptional returns. A meaningful pure relation may express composite reconstruction; write a single equality directly. The bridge must neither exclude legal inputs nor admit incorrect results.

### 6.3 Separate domain conditions from implementation conditions

Problem-domain conditions come from `Pre`; C contributes representability, layout, ownership, index-safety, and overflow conditions. Do not strengthen the mathematical `Pre` with an implementation-derived restriction merely to fit one implementation.

### 6.4 Connect every output to a real channel

Every output component and every branch of `Spec` must map to a real C return value or post-state memory location. An output that exists only at the logical level and has no return or post-state channel is unconnected.

### 6.5 `Ensure` promises only the required final properties

The mathematical part of `Ensure` connects directly to the required final output relation. A helper promises only the abstract result its caller uses. Do not copy input ranges, loop-control state, execution-safety conditions, or intermediate table construction into it. Required output formats and result intervals remain part of the target meaning and must still be expressed accurately by `Spec`.

Retain required spatial resources separately in the contract; simplifying the mathematical promise does not permit omitting their return. Post-state contents become a mathematical promise only when they are an actual output or an abstract result needed by the caller. Return ownership alone for irrelevant workspace. Result and progress predicates both follow the range boundary in §0.

### 6.6 Intermediate annotations retain only necessary state

Keep one `Inv Assert` before every loop, containing only mathematical progress, ranges needed by later execution and proof, live resources, necessary read bindings, and `@pre` bridges. State ranges directly, outside progress predicates. Do not copy entry conditions wholesale or repeat length and interval facts already supplied by array resources.

An ordinary `Assert` supplies only state that symbolic execution cannot recover and later reasoning needs. Do not add an assertion for each ordinary sequential statement, single assignment, or automatically propagated fact. Placement still follows the existing workflow and authoring reference.

### 6.7 Return paths, resource changes, and calls

Check success, failure, and early-return paths reachable under the active configuration and `Require`: return values or output memory, old/new state, ownership transfer, and unchanged resources still covered by this contract. A helper promises only the abstract properties its caller needs, but must not omit necessary failure results or returned resources. Irrelevant workspace still requires only returned ownership, not promises about every internal value. Blocking or non-returning behavior is not an ordinary return, and a partial-correctness proof does not establish termination.

Every additional `Require` condition needs justification. Do not strengthen premises without grounds, weaken `Ensure`, or change the problem's input domain to avoid a failure path. State actual overflow, layout, and access-safety conditions explicitly under §5 and §6.3.

Check actual calls, including function-pointer and macro calls resolvable in the active configuration. A caller's callee contract must agree with the callee's formal definition or existing API declaration. A bare prototype is not a complete specification, and a written specification is not a proved implementation. Repair only within the target and dependency scope of the current handoff; do not split C files, expand verification scope, or designate new trusted functions. Record unresolved calls or missing interfaces in `agent_output.md` with the symbol, evidence, and gap, and follow the existing workflow.

### 6.8 Branches selected by the caller's return-value test

Find the actual caller and determine whether it tests the result, dereferences a returned pointer, reads output parameters or forwards the result. When the caller selects a path by the return value and distinct outcomes carry different mathematical conclusions or resources, express the alternatives with top-level `||` in the C `Ensure`. Each branch states a test on the same actual `__return`, its mathematical conclusion and the spatial resources returned or transferred. Follow the API's zero/nonzero, null/non-null or enum semantics. Preserve all permitted results, including arbitrary nonzero values when applicable.

For an interface returning two arrays on success and only an impossibility conclusion on failure, the success branch supplies its result predicate and both arrays. The failure branch supplies impossibility and returns both arrays with appropriate existential contents, constrained only as promised by the API. Derive internal summaries from these public branches using that call's actual return value.

A caller that forwards the result with identical resources may keep a single overall result relation. An exact-value equality or direct scalar relation that already supplies the facts needed by the caller, with identical resources, can be checked directly without enumerating numeric outcomes. Distinct success/failure conclusions hidden in a result predicate or two implications still require the branch-expression review above. Record a missing top-level `||` as an interface improvement; an incorrect semantic claim requires a counterexample or missing resource.

Check a real caller or a minimal interface-conforming caller: after the return-value test, each path should obtain its mathematical facts and resources without unfolding the backend result predicate. Read-only reviews record the call, selected contract, test and path obligations, marking unexecuted checks as static judgments. Run caller symbolic-execution checks only in tasks authorized for that work and retain the command and evidence. For review-only or definition-only tasks, record the outstanding validation.

### 6.9 Logical binders and C names

Give `With`, `exists` and quantified binders names that distinguish logical contents, pre-state and post-state. Check C parameters, locals, globals and logical binders in the actual annotation scope for shadowing or capture; a logical name must not be mistaken for the current program value. When reusing a helper formula, check its free variables and binding sources. Use parsing or checking tools actually available in the repository. An external document's script name does not establish a dependency, and unrelated functions' local names are not automatically conflicts.

## 7. Ownership of Global Objects

Every file-scope global read or written by the solver belongs to its memory footprint:

- `Require` uses a spatial predicate matching the element type, concrete layout, and actually accessed extent;
- `Ensure` returns the corresponding ownership, binding a fresh logical list when written contents are not otherwise constrained by the mathematical specification;
- use an `undef_*` entry predicate for a work array whose entry contents are irrelevant and are completely overwritten before any read; use initialized `full` when the solver relies on entry contents;
- express the extent used by the code, and retain in `Require` every explicit range needed to make that extent safe;
- a scratch global is implementation state and does not belong in the problem-level `Spec`;
- a function-local `static` has global lifetime and must also be modeled as a nameable, owned global resource.

Do not omit a write-only global. A write still requires entry ownership and returned ownership.

## 8. Two-Dimensional Logical Objects and Concrete Layouts

When a problem object is intrinsically a matrix, grid, table, board, image, or row collection, and row/column structure materially clarifies the contract, use `list (list Z)` or the corresponding nested element type. Do not flatten it merely to reuse a one-dimensional predicate.

- State the outer length, applicable row lengths, and cell ranges. Use nested `Forall` for position-independent cell ranges and valid index guards for conditions that depend on row or column positions.
- A contiguous row-major C block uses the matching typed `Array2Lib` predicate, such as `IntArray2::full(p, rows, cols, matrix)` after confirming its signature.
- A row-pointer array such as `int **` or `char **` uses a matching `PtrArray2Lib` predicate, such as `IntPtrArray2::full(p, rows, matrix)` or `CharPtrArray2::full(p, rows, matrix)` after signature confirmation. State row lengths separately when the predicate has no column-count argument.
- Do not describe pointer-to-pointer storage as one contiguous block, or a contiguous block as independently owned rows.
- Use a two-dimensional operation such as `missing_i` only when an existing library provides the exact compatible name and signature.
- Retain a one-dimensional representation only when the object is genuinely one-dimensional or the full C interface cannot establish a sound two-dimensional shape and layout.

Do not invent a foundational two-dimensional spatial predicate. If no existing predicate matches the element type and concrete layout, do not weaken ownership with an approximation.

## 9. Predicate Availability and Signatures

Every named spatial or assertion predicate in `Require` / `Ensure` must come from an interface supported by the current repository. Its name, argument types, arity, parameter order, predicate category, and import or declaration must all be compatible. Do not introduce a new foundational memory predicate, alias, wrapper, or representation shortcut.

`forall` / `exists`, logical connectives, equality, comparison, arithmetic, and ordinary value-producing expressions are not new named predicates and may be used directly. A problem-level pure predicate remains governed by this skill's definition-hygiene rules: retain one definition in the active case library only when problem semantics or a cross-function interface needs it. Do not use it to wrap simple ranges or fabricate spatial ownership.

If existing spatial predicates and direct logical syntax cannot faithfully express the actual layout and ownership, do not approximate the contract, weaken a condition, or invent an interface with a plausible name.
