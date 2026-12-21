# Generic predicate and record-byte library migration

This directory is being migrated from the current Rocq `PredModule` and the
corresponding Lean modules. It is not yet a completed public entry point.
No missing theorem is represented by `sorry`, an axiom, or an opaque proof.

## Required correspondence inventory

| Family | Source contract | Work remaining |
| --- | --- | --- |
| Generic SLL | Three recursive predicates, ten structural lemmas | All ten kernel-checked; public cell adapters written, final instantiation checks pending |
| Generic DLL | List/segment/queue, ten structural lemmas | All ten kernel-checked; public cell adapters written, final instantiation checks pending |
| Cell specializations | SLL/DLL independent payload/link stores, field projections, integer-pointer instances | Definitions written; focused adapter checks pending |
| 32-bit SLL bounds | Explicit additional pointer-alignment law | Pending; not assumed in generic SLL |
| BST | Key/value order, pure trees/paths, independent node storage, memory predicates and structural laws | Key/value order kernel-checked; pure definitions, predecessor deletion and all 27 public pure helpers written but not kernel-checked; memory migration in progress |
| Undefined record bytes | Chunks, scalar stores, generic element arrays in both directions | 10 raw + 37 uchar/chunk/scalar + 5 generic element-array bridge lemmas kernel-checked |
| Record cell laws | Empty, sepcon, pure and existential composition | Five generic helpers kernel-checked; no concrete record/layout assumptions |
| Initialized bytes | Byte-vector/list bridge and integer reconstruction | Seven raw + three uchar-array bridge lemmas kernel-checked; explicit vector shape/range/encoding/alignment conditions retained |
| Public import | `PredRulesSig`, `ArrayPred`, `FullPredDef` | Added only with real dependencies, without a default layout |

Generic predicates receive their stores and field projections. Architecture
and endian belong to the storage model; a concrete program `CEnv` is separate.
Record-specific pointer proofs must retain the explicit equality between their
program width/alignment and the storage architecture. No default environment
may discharge those conditions by silently changing the statement.

Isolated tests live under `.tmp/predmodule-check`, reuse the existing
`Library_Env_Foundation` heap, and set `quick_and_dirty=false`. Import paths
alone are rewritten in temporary snapshots; production theorem statements and
proofs are unchanged. Production `ROOT` registration is coordinated with the
integration owner after the corresponding files pass.

## Completed focused checks

- `PredModule_Bytes`, `.tmp/predmodule-check/Bytes/result-20261204-123226.json`:
  exit 0, 58.58 seconds including session setup. This checks the current
  `RecordByteBridge.thy` and the five source-backed generic integer operations
  newly added to `CommonAssertion.thy` under its owner's narrow authorization.
- `PredModule_Stage1`, run finishing 20:35:13: the initial SLL nine and DLL seven
  structural lemmas passed. Subsequent additions require their own new check.
- `PredModule_Cells`, `.tmp/predmodule-check/Cells/build-20261204-130746.log`:
  the complete SLL and DLL predicate theories and `PredRulesSig` each passed.
  The session as a whole failed on two adapter theorem-instantiation attributes;
  corrections are awaiting a new run. This is not a completed adapter gate.
- `PredModule_Arrays`, `.tmp/predmodule-check/Arrays/result-20261204-130630.json`:
  exit 0, 63.182 seconds including session setup. All six byte/cell helper theories,
  with 67 lemmas in total, passed together. The result records the exact command
  and all six source hashes. It reuses the separately checked `Library_Env_Core`
  parent; it is not a claim that the final production aggregate has passed.
- Source Rocq `ArrayLib.v` requests `aligned 8` in the convenience Int64 reverse
  bridge although the representation requires only alignment four. Both that
  source contract and a derived `..._aligned4` interface are retained; generated
  32-bit record proofs must not silently require alignment eight.

## Remaining gates and representation notes

- `BstPure.thy`: check the native `Tree.tree` interpretation of the existing
  `BIN_TREE_SIG`, `BinTreeInsert` and `BinTreeDelete` locales, the inside-out
  path constructors, predecessor result projections and `tree_delete'`.
  HOL does not have the source's arbitrary dependent `Sort` eliminator;
  the existing free-tree representation supplies its native induction/fold
  interface. This is an explicit representation boundary, not a new axiom.
- `BstFacts.thy`: all 27 source public helper names are present as proof
  drafts, together with seven intermediate/correctness lemmas. None of this
  theory has yet been claimed as kernel-passed. The exact public set is:
  `keys_inclusion_lt1`, `keys_inclusion_lt2`, `make_tree_keys_include`,
  `key_set_combine_tree_app`, `key_set_combine_tree_find_pre`,
  `delete_keys_include`, `key_set_in_root`, `pre_key_subset_tree`,
  `pre_key_lt_root`, `pre_key_gt_root`, `rt_key_lt_combine_pre`,
  `searchtree_pre_combine`, `pre_key_gt_left_tr_key`,
  `tree_kv_make_tree_equiv`, `tree_kv_key_l`, `tree_kv_key_r`,
  `tree_kv_combine_tree_iff`, `tree_kv_key_combine_lt`,
  `tree_kv_key_combine_gt`, `tree_kv_pre`, `tree_kv_combine_make`,
  `tree_kv_lt_pre`, `tree_kv_pre_max`, `tree_kv_unique_in_pre`,
  `tree_kv_key_l_del`, `tree_kv_key_r_del`, `tree_kv_delete_neq`.
- `BstNodeStore.thy` and `BstMemory.thy`: independent key/value stores,
  actual architecture-dependent pointer link equalities, four memory
  predicates, and eleven structural lemmas are written but unverified.
  `store_ptb_store_tree` remains to be implemented. The integer instance
  retains `INT_MIN/INT_MAX`; the generic interface has no integer bound.
- SLL 32-bit bounds and the final `ArrayPred`/`FullPredDef` public aggregate
  remain unimplemented. They will not be replaced by default-layout imports
  or exports of missing theories.
