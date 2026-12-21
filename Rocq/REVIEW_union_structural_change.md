# Review notes: structural/CEnv/array changes for union support

This commit syncs qcp-binary-democases with the new structural layout design used by annotated_simplec and repairs the affected examples.

The main design point is:

- C layout facts are provided through a typeclass-style `CEnv`, so C notations and `eval_addr_expr`/`field_address` lemmas can be resolved from the current program/header environment.
- Header-level generated `*_def.v` files hold reusable layout/CEnv information. Program files import the def files corresponding to their headers instead of baking a single global program layout into every predicate library.
- Array predicates are refactored so exact element storage, array address layout, and indexed segment folding are separated. User-facing proofs should continue to use public array predicates/lemmas and notation-level bridges, not internal `at_` or `store_array_rec`.

## 1. Core interfaces and build wiring

These files are the root of the structural change. They are necessary because union/struct support needs reusable layout information, and array lemmas must no longer depend on per-element shift axioms.

- `SeparationLogic/CNotation.v`
  - Makes C notation and address-expression reasoning depend on the current `CEnv`.
  - Keeps `field_address` and `eval_addr_expr` available through the same notation layer expected by examples.
- `SeparationLogic/CommonAssertion.v`
  - Splits exact element cells from array-index layout.
  - Keeps pointer-as-array-element support internal to the library rather than exposing it in user proof scripts.
- `SeparationLogic/PredModule/ArrayLibCore.v`
  - Introduces explicit indexed addressing and derives shift-style facts from definitions.
  - Adds public bridge lemmas such as `at_addr` / `undef_at_addr` so old notation-shaped goals can still use array merge lemmas.
- `SeparationLogic/PredModule/ArrayLib.v`
  - Updates the exported array interface to the new core.
- `SeparationLogic/PredModule/PtrArray2LibCore.v`
  - Updates two-dimensional pointer arrays to use the new indexed-array basis.
- `stdlib/string_lib.v`
  - Updates string predicates/proofs to the new char-array interface.
- `Makefile`
  - Adds generated header-level def files that must be compiled for the refreshed example sets.

## 2. Header-bound generated def files

These files are generated layout/CEnv artifacts for headers or examples that use struct/union/typedef layout information. They are needed so predicate libraries and proof files can import reusable layout facts instead of depending on a single hard-coded program module.

- `examples/Applications_human/hashtable/hashtbl_def.v`
- `examples/QCP_demos_human/bst_def.v`
- `examples/QCP_demos_human/bst_fp_def.v`
- `examples/QCP_demos_human/dll_queue_def.v`
- `examples/QCP_demos_LLM/bst_fp_def.v`
- `examples/QCP_demos_LLM/dll_queue_def.v`

## 3. Predicate and support libraries migrated to the new CEnv/layout view

These files changed because their predicates mention struct fields, pointer fields, or generated layout facts. The repairs keep the public predicate names usable while moving the concrete field-address interpretation to imported/generated CEnv instances.

- `examples/Applications_human/CDCL/CDCL_qcp_lib.v`
- `examples/Applications_human/convex_hull/convex_hull_lib.v`
- `examples/Applications_human/fme_ge_gmp/fme/fme_gmp_lib.v`
- `examples/Applications_human/fme_ge_gmp/gmp/GmpAux.v`
- `examples/Applications_human/fme_ge_gmp/gmp/GmpDiv.v`
- `examples/Applications_human/fme/implement_lemma.v`
- `examples/Applications_human/hashtable/hashtbl_lib.v`
- `examples/Applications_human/LiteOS/lib/dll.v`
- `examples/Applications_human/LiteOS/lib/glob_vars_and_defs.v`
- `examples/Applications_human/minigmp/GmpAux.v`
- `examples/Applications_human/minigmp_sumlib/GmpAux.v`
- `examples/Applications_human/typeinfer/typeinfer_lib.v`
- `examples/LLM_bench/Algorithms/convex_hull_float/convex_hull_float_lib.v`
- `examples/LLM_bench/Algorithms/DFS/DFS_adjacency_list_lib.v`
- `examples/LLM_bench/Algorithms/DFS/DFS_adjacency_matrix_2Darray_lib.v`
- `examples/LLM_bench/Algorithms/Prim/prim_adjacency_matrix_lib.v`
- `examples/LLM_bench/Algorithms/Prim/prim_forward_star_heap_lib.v`
- `examples/LLM_bench/Engineering/string/strcat_lib.v`
- `examples/QCP_demos_human/bst_lib.v`
- `examples/QCP_demos_human/bst_fp_lib.v`
- `examples/QCP_demos_human/dll_queue_lib.v`
- `examples/QCP_demos_human/dll_shape_lib.v`
- `examples/QCP_demos_LLM/bst_fp_lib.v`
- `examples/QCP_demos_LLM/dll_queue_lib.v`
- `examples/QCP_demos_LLM/dll_shape_lib.v`
- `examples/QCP_demos_LLM/graph_matrix_lib.v`

## 4. Generated goals and strategy checks refreshed

These files were regenerated or adjusted because the generated proof environment now imports header/program def files and because array strategy goals see the new public array bridge lemmas.

- `examples/Applications_human/CDCL/CDCL_qcp_strategy_goal.v`
- `examples/Applications_human/CDCL/CDCL_qcp_strategy_proof.v`
- `examples/Applications_human/convex_hull/point_array_strategy_goal.v`
- `examples/Applications_human/convex_hull/point_array_strategy_proof.v`
- `examples/Applications_human/fme_ge_gmp/fme/fme_gmp_strategy_goal.v`
- `examples/Applications_human/fme_ge_gmp/ge/ge_gmp_array_strategy_goal.v`
- `examples/Applications_human/fme/fme_strategy_goal.v`
- `examples/Applications_human/fme/fme_strategy_proof.v`
- `examples/Applications_human/hashtable/hashtbl_strategy_proof.v`
- `examples/Applications_human/los_sortlink_strategy_proof.v`
- `examples/Applications_human/mergeablelist/sll_project_strategy_goal.v`
- `examples/Applications_human/mergeablelist/sll_project_strategy_proof.v`
- `examples/Applications_human/typeinfer/typeinfer_strategy_proof.v`
- `examples/LLM_bench/Algorithms/convex_hull_float/pointf_array_strategy_goal.v`
- `examples/LLM_bench/Algorithms/convex_hull_float/pointf_array_strategy_proof.v`
- `examples/QCP_demos_human/array_shape_strategy_goal.v`
- `examples/QCP_demos_human/array_shape_strategy_proof.v`
- `examples/QCP_demos_human/avl_strategy_proof.v`
- `examples/QCP_demos_human/bst_fp_strategy_goal.v`
- `examples/QCP_demos_human/bst_fp_strategy_proof.v`
- `examples/QCP_demos_human/char_array_strategy_goal.v`
- `examples/QCP_demos_human/char_array_strategy_proof.v`
- `examples/QCP_demos_human/common_strategy_proof.v`
- `examples/QCP_demos_human/dll_shape_strategy_goal.v`
- `examples/QCP_demos_human/dll_shape_strategy_proof.v`
- `examples/QCP_demos_human/int_array_strategy_goal.v`
- `examples/QCP_demos_human/int_array_strategy_proof.v`
- `examples/QCP_demos_human/poly_sll_strategy_proof.v`
- `examples/QCP_demos_human/sll_shape_strategy_proof.v`
- `examples/QCP_demos_human/sll_strategy_proof.v`
- `examples/QCP_demos_human/uint_array_strategy_goal.v`
- `examples/QCP_demos_human/uint_array_strategy_proof.v`
- `examples/QCP_demos_human/undef_uint_array_strategy_goal.v`
- `examples/QCP_demos_human/undef_uint_array_strategy_proof.v`
- `examples/QCP_demos_LLM/array_shape_strategy_goal.v`
- `examples/QCP_demos_LLM/array_shape_strategy_proof.v`
- `examples/QCP_demos_LLM/array2_strategy_goal.v`
- `examples/QCP_demos_LLM/array2_strategy_proof.v`
- `examples/QCP_demos_LLM/array3_strategy_goal.v`
- `examples/QCP_demos_LLM/array3_strategy_proof.v`
- `examples/QCP_demos_LLM/avl_strategy_proof.v`
- `examples/QCP_demos_LLM/bst_fp_strategy_goal.v`
- `examples/QCP_demos_LLM/bst_fp_strategy_proof.v`
- `examples/QCP_demos_LLM/char_array_strategy_goal.v`
- `examples/QCP_demos_LLM/char_array_strategy_proof.v`
- `examples/QCP_demos_LLM/dll_shape_strategy_goal.v`
- `examples/QCP_demos_LLM/dll_shape_strategy_proof.v`
- `examples/QCP_demos_LLM/graph_matrix_strategy_goal.v`
- `examples/QCP_demos_LLM/graph_matrix_strategy_proof.v`
- `examples/QCP_demos_LLM/int_array_strategy_goal.v`
- `examples/QCP_demos_LLM/int_array_strategy_proof.v`
- `examples/QCP_demos_LLM/int_ptr_array2_strategy_goal.v`
- `examples/QCP_demos_LLM/int_ptr_array2_strategy_proof.v`
- `examples/QCP_demos_LLM/poly_sll_strategy_proof.v`
- `examples/QCP_demos_LLM/ptr_array2_strategy_goal.v`
- `examples/QCP_demos_LLM/ptr_array2_strategy_proof.v`
- `examples/QCP_demos_LLM/sll_strategy_proof.v`
- `examples/QCP_demos_LLM/uint_array_strategy_goal.v`
- `examples/QCP_demos_LLM/uint_array_strategy_proof.v`
- `examples/QCP_demos_LLM/undef_uint_array_strategy_goal.v`
- `examples/QCP_demos_LLM/undef_uint_array_strategy_proof.v`
- `examples/QCP_demos_tutorial/swap_simple5_strategy_proof.v`

## 5. QCP_demos_human manual proofs repaired

These files were repaired after regenerating/importing the new def files. Most changes are either CEnv import normalization or array bridge rewrites before applying existing public array lemmas.

- `examples/QCP_demos_human/bst_delete_rec_goal.v`
- `examples/QCP_demos_human/bst_delete_rec_proof_manual.v`
- `examples/QCP_demos_human/bst_delete_rec2_goal.v`
- `examples/QCP_demos_human/bst_delete_rec2_proof_manual.v`
- `examples/QCP_demos_human/bst_fp_delete_goal.v`
- `examples/QCP_demos_human/bst_fp_delete_proof_manual.v`
- `examples/QCP_demos_human/bst_fp_insert_goal.v`
- `examples/QCP_demos_human/bst_fp_insert_proof_manual.v`
- `examples/QCP_demos_human/bst_insert_goal.v`
- `examples/QCP_demos_human/bst_insert_proof_manual.v`
- `examples/QCP_demos_human/bst_insert_rec_goal.v`
- `examples/QCP_demos_human/bst_insert_rec_proof_manual.v`
- `examples/QCP_demos_human/dll_queue_goal.v`
- `examples/QCP_demos_human/dll_queue_proof_manual.v`
- `examples/QCP_demos_human/int_array_merge_rel_proof_manual.v`
- `examples/QCP_demos_human/kmp_rel_proof_manual.v`
- `examples/QCP_demos_human/sll_merge_rel_proof_manual.v`
- `examples/QCP_demos_human/sum_proof_manual.v`

## 6. QCP_demos_LLM manual/generated proofs repaired

These are the LLM-friendly copies of the same structural examples plus array examples. They keep the previous design style for that example family, but are refreshed so the new CEnv/array interfaces compile.

- `examples/QCP_demos_LLM/bst_fp_delete_goal.v`
- `examples/QCP_demos_LLM/bst_fp_delete_proof_manual.v`
- `examples/QCP_demos_LLM/bst_fp_insert_goal.v`
- `examples/QCP_demos_LLM/bst_fp_insert_proof_manual.v`
- `examples/QCP_demos_LLM/dll_queue_goal.v`
- `examples/QCP_demos_LLM/dll_queue_proof_manual.v`
- `examples/QCP_demos_LLM/int_array_merge_rel_proof_manual.v`
- `examples/QCP_demos_LLM/kmp_rel_proof_manual.v`
- `examples/QCP_demos_LLM/sll_proof_manual.v`
- `examples/QCP_demos_LLM/sll_queue_proof_manual.v`
- `examples/QCP_demos_LLM/sll_split_while_proof_manual.v`
- `examples/QCP_demos_LLM/sum_proof_manual.v`
- `examples/QCP_demos_LLM/two_d_char_ptr_array_proof_manual.v`
- `examples/QCP_demos_LLM/two_d_int_array_proof_manual.v`
- `examples/QCP_demos_LLM/two_d_int_ptr_array_proof_manual.v`

## 7. LLM_bench repairs

These examples are not primarily union examples, but they exercise arrays, pointer arrays, strings, and struct fields. The changes are necessary because the public array interface and CEnv-driven notation changed underneath them.

- `examples/LLM_bench/Algorithms/bucket_sort/bucket_sort_proof_manual.v`
- `examples/LLM_bench/Algorithms/coin_change/coin_change_proof_manual.v`
- `examples/LLM_bench/Algorithms/counting_sort/counting_sort_proof_manual.v`
- `examples/LLM_bench/Algorithms/DFS/DFS_adjacency_list_proof_manual.v`
- `examples/LLM_bench/Algorithms/DFS/DFS_adjacency_matrix_2Darray_proof_manual.v`
- `examples/LLM_bench/Algorithms/Dijkstra/Dijkstra_linked_forward_star_decrease_key_proof_manual.v`
- `examples/LLM_bench/Algorithms/kosaraju/dfs2_proof_auto.v`
- `examples/LLM_bench/Algorithms/lcs_n/lcs_n_proof_manual.v`
- `examples/LLM_bench/Algorithms/merging_stones/merging_stones_proof_manual.v`
- `examples/LLM_bench/Algorithms/paint_house_ii/paint_house_ii_proof_manual.v`
- `examples/LLM_bench/Algorithms/Prim/prim_adjacency_matrix_proof_manual.v`
- `examples/LLM_bench/Algorithms/Prim/prim_adjacency_matrix_return_matrix_proof_manual.v`
- `examples/LLM_bench/Algorithms/Prim/prim_forward_star_heap_proof_manual.v`
- `examples/LLM_bench/Algorithms/stock_trading/stock_trading_proof_manual_part1.v`
- `examples/LLM_bench/Algorithms/stock_trading/stock_trading_proof_manual_part2.v`
- `examples/LLM_bench/Algorithms/stock_trading/stock_trading_proof_manual_part3.v`
- `examples/LLM_bench/Algorithms/stock_trading/stock_trading_proof_manual_part4.v`
- `examples/LLM_bench/Algorithms/stock_trading/stock_trading_proof_manual_part5.v`
- `examples/LLM_bench/Algorithms/streetlight/streetlight_proof_manual.v`
- `examples/LLM_bench/Data_structures/priority_queue/priority_queue_proof_manual.v`
- `examples/LLM_bench/Engineering/string/memchr_proof_manual.v`
- `examples/LLM_bench/Engineering/string/search_proof_manual.v`
- `examples/LLM_bench/Engineering/string/strcat_proof_manual.v`
- `examples/LLM_bench/Engineering/string/strcpy_proof_manual.v`

## 8. Applications_human repairs

These examples stress larger proof scripts and application libraries. The changes are needed for one of three reasons: CEnv import/layout normalization, public array bridge lemmas, or preserving old cancellation shape after the array/predicate refactor.

- `examples/Applications_human/alpha_equiv/thm_apply_proof_manual.v`
- `examples/Applications_human/CDCL/CDCL_qcp_proof_common.v`
- `examples/Applications_human/CDCL/CDCL_qcp_proof_manual_part1.v`
- `examples/Applications_human/CDCL/CDCL_qcp_proof_manual_part2.v`
- `examples/Applications_human/CDCL/CDCL_qcp_proof_manual_part3.v`
- `examples/Applications_human/CDCL/CDCL_qcp_proof_manual_part4.v`
- `examples/Applications_human/CDCL/CDCL_qcp_proof_manual_part5.v`
- `examples/Applications_human/convex_hull/graham_scan_dedup_proof_manual.v`
- `examples/Applications_human/convex_hull/graham_scan_proof_manual.v`
- `examples/Applications_human/fme_ge_gmp/gmp/gmp_udiv_qr_3by2_proof_manual_part1.v`
- `examples/Applications_human/fme_ge_gmp/gmp/gmp_udiv_qr_3by2_proof_manual_part2.v`
- `examples/Applications_human/fme_ge_gmp/gmp/mpn_add_1_proof_manual.v`
- `examples/Applications_human/fme_ge_gmp/gmp/mpn_sub_1_proof_manual.v`
- `examples/Applications_human/fme_ge_gmp/gmp/mpz_tdiv_q_2exp_proof_manual.v`
- `examples/Applications_human/fme/fme_proof_manual.v`
- `examples/Applications_human/hashtable/hashtbl_proof_manual_hashtbl_clear.v`
- `examples/Applications_human/hashtable/hashtbl_proof_manual_hashtbl_find.v`
- `examples/Applications_human/hashtable/hashtbl_proof_manual_hashtbl_findref.v`
- `examples/Applications_human/hashtable/hashtbl_proof_manual_hashtbl_remove.v`
- `examples/Applications_human/LiteOS/GetSortLinkNextExpireTime_proof_manual.v`
- `examples/Applications_human/LiteOS/List_Add_proof_manual.v`
- `examples/Applications_human/LiteOS/LOS_ListDelete_proof_manual.v`
- `examples/Applications_human/LiteOS/LOS_ListDelInit_proof_manual.v`
- `examples/Applications_human/LiteOS/OsAdd2SortLink_proof_manual.v`
- `examples/Applications_human/LiteOS/OsDeleteSortLink_proof_manual.v`
- `examples/Applications_human/LiteOS/OsGetNextExpireTime_proof_manual.v`
- `examples/Applications_human/LiteOS/OsSortLinkGetNextExpireTime_proof_manual.v`
- `examples/Applications_human/LiteOS/OsSortLinkResponseTimeConvertFreq_proof_manual.v`
- `examples/Applications_human/minigmp/gmp_proof_manual_part2.v`
- `examples/Applications_human/minigmp/gmp_proof_manual_part4.v`
- `examples/Applications_human/minigmp/gmp_proof_manual_part5.v`
- `examples/Applications_human/minigmp_sumlib/gmp_proof_manual_part2.v`
- `examples/Applications_human/minigmp_sumlib/gmp_proof_manual_part4.v`
- `examples/Applications_human/minigmp_sumlib/gmp_proof_manual_part5.v`
- `examples/Applications_human/typeinfer/typeinfer_proof_manual.v`

## 9. Proof-style audit notes

The qcp-binary-democases repairs intentionally avoid adding the proof-script constructs the project does not want exposed in user proofs:

- no new `entailer!`
- no `sepcon_assoc_change`
- no `derivable1_trans`
- no `derivable1_refl_tac`
- no added `apply derivable1_refl`
- no `left_intro`
- no `derives_self_by_cancel`
- no `unify_asrt`
- no `unfold derivable1`, `unfold andp`, or `unfold coq_prop`
- no user-proof direct use of `store_array_rec`, internal `at_`, or `StorePtrAsElement`

Where an old proof expected an array cell in notation form but the library lemma expected the explicit indexed predicate, the repair uses public bridge rewrites such as:

- `IntArray.at_addr`
- `UIntArray.at_addr`
- `CharArray.at_addr`
- `UIntArray.undef_at_addr`

This keeps the exposed proof style close to the old scripts while making the new array internals compile.

## 10. Verification performed

The following commands were run successfully:

```text
cd D:\coq\qcp-binary-democases\Rocq\unifysl
mingw32-make depend
mingw32-make -j4

cd D:\coq\qcp-binary-democases\Rocq
mingw32-make clean
mingw32-make depend
mingw32-make -j4
mingw32-make examples-qcp-democases examples-llm-friendly-cases examples-qcp-demo-tutorial examples-llm-bench examples-applications -j4
```

Additional targeted checks after later proof-script cleanup:

```text
mingw32-make examples/Applications_human/hashtable/hashtbl_lib.vo -j4
mingw32-make -W examples/Applications_human/typeinfer/typeinfer_proof_manual.v examples/Applications_human/typeinfer/typeinfer_proof_manual.vo -j4
mingw32-make examples-applications -j4
mingw32-make examples-qcp-democases examples-llm-friendly-cases examples-qcp-demo-tutorial examples-llm-bench examples-applications -j4
git diff --check
```

`git diff --check` reports only CRLF normalization warnings from Git, not whitespace errors.
