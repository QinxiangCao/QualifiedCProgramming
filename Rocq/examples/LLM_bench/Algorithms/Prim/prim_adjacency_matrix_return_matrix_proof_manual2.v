From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_return_matrix_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_return_matrix_c_program.
#[local] Existing Instance prim_adjacency_matrix_return_matrix_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_return_matrix_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib.
Require Import ListLib.Base.Positional.
Local Open Scope sac.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_17_1_running : prim_adjacency_matrix_return_matrix_entail_wit_17_1_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    apply min_vertex_in_range_empty.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_17_2_running : prim_adjacency_matrix_return_matrix_entail_wit_17_2_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    apply min_vertex_in_range_empty.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_18_1_running : prim_adjacency_matrix_return_matrix_entail_wit_18_1_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s_after.
  replace ((i + 1) - 1) with i by lia.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  intro Hremaining.
  eapply unfinished_connected_state_has_candidate_vertex_by_count; eauto.
  - exact (prim_connected _ _ PreH12).
  - exists src. exact (proj1 PreH18).
  - lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_18_2_running : prim_adjacency_matrix_return_matrix_entail_wit_18_2_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  Exists l_visited l_lowcost l_vertex_parent l_edge_parent s_after.
  replace ((i + 1) - 1) with i by lia.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  intro Hremaining.
  eapply unfinished_connected_state_has_candidate_vertex_by_count; eauto.
  - exact (prim_connected _ _ PreH12).
  - exists src. exact (proj1 PreH18).
  - lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_19_1_running : prim_adjacency_matrix_return_matrix_entail_wit_19_1_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n
    (prim_adjacency_matrix_graph_model n g 1000000000)
    graph matrix).
  Intros_p Hmodel.
  Exists (@nil (list Z)) l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s (Prim.graph_in_state s).
  split_pure_spatial.
  - sep_apply (PtrArray.undef_full_to_undef_seg retval n).
    unfold IntPtrArray2.full.
    Exists (@nil Z).
    unfold IntPtrArray2.row_blocks; simpl.
    rewrite (PtrArray.full_empty retval 0).
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]. change (emp |-- emp). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold prim_state_graph_matches; reflexivity.
    + reflexivity.
    + eapply safeExec_conseq.
      * eapply Prim2_loop_finish; eauto using prim_graph_valid.
      * unfold prim_state_is, prim_state_graph_matches. intros t ->. reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_19_2_running : prim_adjacency_matrix_return_matrix_entail_wit_19_2_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n
    (prim_adjacency_matrix_graph_model n g 1000000000)
    graph matrix).
  Intros_p Hmodel.
  Exists (@nil (list Z)) l_visited_2 l_lowcost_2 l_vertex_parent_2 l_edge_parent_2 s (Prim.graph_in_state s).
  split_pure_spatial.
  - sep_apply (PtrArray.undef_full_to_undef_seg retval n).
    unfold IntPtrArray2.full.
    Exists (@nil Z).
    unfold IntPtrArray2.row_blocks; simpl.
    rewrite (PtrArray.full_empty retval 0).
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]. change (emp |-- emp). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold prim_state_graph_matches; reflexivity.
    + reflexivity.
    + eapply safeExec_conseq.
      * eapply Prim2_loop_finish; eauto using prim_graph_valid.
      * unfold prim_state_is, prim_state_graph_matches. intros t ->. reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_20_running : prim_adjacency_matrix_return_matrix_entail_wit_20_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists result_matrix retval (@nil Z) l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg.
  split_pure_spatial.
  - rewrite IntArray.seg_empty. rewrite IntArray.undef_full_to_undef_seg.
    split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; reflexivity].
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_21_running : prim_adjacency_matrix_return_matrix_entail_wit_21_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists result_matrix row_ptr (row_prefix ++ (1000000000 :: nil)) l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    subst row_prefix. unfold repeat_Z. rewrite Z2Nat.inj_add by lia.
    rewrite repeat_app. reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_22_running : prim_adjacency_matrix_return_matrix_entail_wit_22_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = n) by lia. subst j.
  Exists (result_matrix ++ (row_prefix :: nil)) l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    unfold IntPtrArray2.full. Intros ptrs.
    Exists (ptrs ++ (row_ptr :: nil)).
    split_pure_spatial.
    + unfold IntPtrArray2.row_blocks.
      rewrite combine_app by (apply Nat2Z.inj; rewrite <- !Zlength_correct; lia).
      rewrite map_app, logic_equiv_iter_sepcon_app. simpl.
      unfold IntPtrArray2.row_block. simpl.
      rewrite logic_equiv_iter_sepcon_cons, logic_equiv_iter_sepcon_nil.
      change IntPtrArray2.ElemArray.full with IntArray.full.
      assert (Zlength row_prefix = n) as Hr.
      { subst row_prefix. unfold repeat_Z. rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity. }
      rewrite Hr.
      sep_apply (IntArray.seg_to_full row_ptr 0 n row_prefix).
      replace (row_ptr + 0 * sizeof(INT)) with row_ptr by lia.
      replace (n - 0) with n by lia.
      sep_apply (PtrArray.full_to_seg mst i ptrs).
      sep_apply (PtrArray.seg_single mst i row_ptr).
      sep_apply (PtrArray.seg_merge_to_full mst 0 i (i+1) ptrs (row_ptr :: nil) ltac:(lia)).
      replace (mst + 0 * sizeof(PTR)) with mst by lia.
      replace (i + 1 - 0) with (i+1) by lia.
      repeat progress cancel. unfold derivable1; intros; assumption.
    + split_pures; dump_pre_spatial; rewrite !Zlength_app, !Zlength_cons, !Zlength_nil; lia.
  - split_pures; dump_pre_spatial; auto; try lia.
    subst result_matrix row_prefix. unfold inf_matrix, repeat_Z.
    rewrite Z2Nat.inj_add by lia. rewrite repeat_app. reflexivity.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_23_running : prim_adjacency_matrix_return_matrix_entail_wit_23_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i.
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg.
  rewrite PtrArray.undef_seg_empty.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    subst result_matrix. apply result_matrix_parent_prefix_zero_inf_matrix; auto; lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_24_running : prim_adjacency_matrix_return_matrix_entail_wit_24_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (GraphMatrixPtr.store_graph_elim n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  pose proof (proj1 Hmodel) as Hshape.
  destruct Hshape as [Hlen Hrows].
  rewrite (Znth_indep matrix (Znth i l_vertex_parent 0) inhabitant nil) by lia.
  sep_apply (IntPtrArray2.full_split_to_missing_i graph (Znth i l_vertex_parent 0) n matrix ltac:(lia)).
  Intros rp.
  rewrite Hrows by lia.
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg rp.
  split_pure_spatial.
  - cancel (IntPtrArray2.missing_i graph n (Znth i l_vertex_parent 0) rp matrix).
    change IntPtrArray2.ElemArray.full with IntArray.full.
    cancel (IntArray.full rp n (Znth (Znth i l_vertex_parent 0) matrix nil)).
    replace (graph + Znth i l_vertex_parent 0 * ptr_size_Z)
      with (graph + Znth i l_vertex_parent 0 * 4)
      by (rewrite ptr_size_Z_eq_4; lia).
    cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_25_running : prim_adjacency_matrix_return_matrix_entail_wit_25_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 PreH18) as Hshape.
  destruct Hshape as [Hlen Hrows].
  pose proof (proj1 PreH17) as Hrshape.
  rewrite Hlen in Hrshape.
  destruct Hrshape as [Hrlen Hrrows].
  rewrite (Znth_indep matrix p inhabitant nil) by lia.
  rewrite <- (Hrows p ltac:(lia)) at 1.
  sep_apply (IntPtrArray2.full_split_to_missing_i mst p n result_matrix ltac:(lia)).
  Intros rp.
  rewrite Hrrows by lia.
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg rp.
  rewrite (Znth_indep result_matrix p inhabitant nil) by lia.
  split_pure_spatial.
  - change IntPtrArray2.ElemArray.full with IntArray.full.
    cancel (IntArray.full rp n (Znth p result_matrix nil)).
    cancel (IntPtrArray2.missing_i mst n p rp result_matrix).
    cancel (IntArray.full visited n l_visited).
    cancel (IntArray.full lowcost n l_lowcost).
    cancel (IntArray.full vertex_parent n l_vertex_parent).
    sep_apply_r_atomic (GraphMatrixPtr.store_graph_intro n
      (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix PreH18).
    pose proof (int_ptr_array2_missing_store_row_merge_to_full graph p n
      row_ptr matrix (Znth p matrix nil) ltac:(lia)) as Hmerge.
    rewrite replace_Znth_Znth in Hmerge by lia.
    sep_apply_r_atomic Hmerge.
    cancel (IntPtrArray2.missing_i graph n p row_ptr matrix).
    cancel (IntArray.full row_ptr (Zlength (Znth p matrix nil)) (Znth p matrix nil)).
    change (((mst + p * sizeof(PTR)) # Ptr |-> rp) **
      ((graph + p * sizeof(PTR)) # Ptr |-> row_ptr) |--
      ((graph + p * sizeof(PTR)) # Ptr |-> row_ptr) **
      ((mst + p * sizeof(PTR)) # Ptr |-> rp)).
    cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_26_running : prim_adjacency_matrix_return_matrix_entail_wit_26_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  pose proof (proj1 (proj1 Hmodel)) as Hlen.
  pose proof (proj1 PreH18) as Hrshape.
  rewrite Hlen in Hrshape.
  pose proof Hrshape as [Hrlen Hrrows].
  rewrite (Znth_indep result_matrix p inhabitant nil) by lia.
  assert (Hrowlen : Zlength (replace_Znth i w (Znth p result_matrix nil)) = n).
  { rewrite Zlength_replace_Znth. apply Hrrows; lia. }
  replace (IntArray.full mst_row n (replace_Znth i w (Znth p result_matrix nil))) with (IntArray.full mst_row (Zlength (replace_Znth i w (Znth p result_matrix nil))) (replace_Znth i w (Znth p result_matrix nil))) by (rewrite Hrowlen; reflexivity).
  pose proof (int_ptr_array2_missing_store_row_merge_to_full mst p n mst_row
    result_matrix (replace_Znth i w (Znth p result_matrix nil)) ltac:(lia)) as Hmerge.
  change (IntPtrArray2.missing_i mst n p mst_row result_matrix **
    ((mst + p * sizeof(PTR)) # Ptr |-> mst_row) **
    IntArray.full mst_row (Zlength (replace_Znth i w (Znth p result_matrix nil)))
      (replace_Znth i w (Znth p result_matrix nil)) |--
    IntPtrArray2.full mst n (replace_Znth p
      (replace_Znth i w (Znth p result_matrix nil)) result_matrix)) in Hmerge.
  sep_apply_l_atomic Hmerge.
  fold (set_matrix_entry result_matrix p i w).
  pose proof (set_matrix_entry_shape n result_matrix p i w Hrshape ltac:(lia)) as [Hulen Hurows].
  sep_apply (IntPtrArray2.full_split_to_missing_i mst i n (set_matrix_entry result_matrix p i w) ltac:(lia)).
  Intros rp.
  rewrite Hurows by lia.
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg rp.
  rewrite (Znth_indep (set_matrix_entry result_matrix p i w) i inhabitant nil) by lia.
  split_pure_spatial.
  - change IntPtrArray2.ElemArray.full with IntArray.full.
    repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_27_running : prim_adjacency_matrix_return_matrix_entail_wit_27_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  prop_apply_p (IntArray.full_Zlength vertex_parent n l_vertex_parent).
  Intros_p Hplen.
  pose proof (proj1 (proj1 Hmodel)) as Hilen.
  pose proof (proj1 PreH18) as Hshape.
  rewrite Hilen in Hshape.
  pose proof (set_matrix_entry_shape n result_matrix p i w Hshape ltac:(lia)) as Hupdated.
  destruct Hupdated as [Hulen Hurows].
  assert (Hrow : Zlength (replace_Znth p w (Znth i (set_matrix_entry result_matrix p i w) nil)) = n).
  { rewrite Zlength_replace_Znth_local. apply Hurows; lia. }
  rewrite (Znth_indep (set_matrix_entry result_matrix p i w) i inhabitant nil) by lia.
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg.
  split_pure_spatial.
  - idtac.
    pose proof (int_ptr_array2_missing_store_row_merge_to_full mst i n mst_row (set_matrix_entry result_matrix p i w) (replace_Znth p w (Znth i (set_matrix_entry result_matrix p i w) nil)) ltac:(lia)) as Hmerge.
    rewrite Hrow in Hmerge.
    change (IntPtrArray2.missing_i mst n i mst_row
      (set_matrix_entry result_matrix p i w) **
      ((mst + i * sizeof(PTR)) # Ptr |-> mst_row) **
      IntArray.full mst_row n
        (replace_Znth p w (Znth i (set_matrix_entry result_matrix p i w) nil)) |--
      IntPtrArray2.full mst n (replace_Znth i
        (replace_Znth p w (Znth i (set_matrix_entry result_matrix p i w) nil))
        (set_matrix_entry result_matrix p i w))) in Hmerge.
    sep_apply_l_atomic Hmerge.
    unfold set_undirected_matrix_entry, set_matrix_entry.
    cancel.
  - split_pures; dump_pre_spatial; try assumption.
    eapply result_matrix_parent_prefix_step; eauto; try lia.
    + rewrite (Znth_indep l_vertex_parent i (-1) 0) by lia. assumption.
    + unfold matrix_entry. rewrite <- (Znth_indep matrix p inhabitant nil) by lia. assumption.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_1_running : prim_adjacency_matrix_return_matrix_entail_wit_28_1_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (set_undirected_matrix_entry result_matrix p i w) l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; auto; lia].
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_2_running : prim_adjacency_matrix_return_matrix_entail_wit_28_2_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  prop_apply_p (IntArray.full_Zlength vertex_parent n l_vertex_parent).
  Intros_p Hplen.
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg.
  split_pure_spatial; [repeat progress cancel | ].
  split_pures; dump_pre_spatial; try assumption; try lia.
  eapply result_matrix_parent_prefix_skip_negative_parent; eauto; try lia.
  rewrite (Znth_indep l_vertex_parent i (-1) 0) by lia. lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_entail_wit_28_3_running : prim_adjacency_matrix_return_matrix_entail_wit_28_3_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  prop_apply_p (IntArray.full_Zlength vertex_parent n l_vertex_parent).
  Intros_p Hplen.
  Exists result_matrix l_visited l_lowcost l_vertex_parent l_edge_parent s_after rg.
  split_pure_spatial; [repeat progress cancel | ].
  split_pures; dump_pre_spatial; try assumption; try lia.
  eapply result_matrix_parent_prefix_skip_large_parent; eauto; try lia.
  rewrite (Znth_indep l_vertex_parent i (-1) 0) by lia. lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_return_wit_1_running : prim_adjacency_matrix_return_matrix_return_wit_1_running.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n
    (prim_adjacency_matrix_graph_model n g 1000000000)
    graph matrix).
  Intros_p Hmodel.
  assert (Hi : i = n) by lia.
  subst i.
  Exists rg result_matrix.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    + exact PreH16.
    + eapply prim_result_matrix_matches_from_parent_prefix; eauto.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec : prim_adjacency_matrix_return_matrix_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists matrix g src
    (result_state (initStPred g src)
       (Prim2 g)).
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; lia);
    try (dump_pre_spatial;
      apply safeExec_result_state;
      exists (initSt g src);
      reflexivity).
  cancel (graph_matrix_lib.GraphMatrixPtr.store_graph n
    (prim_adjacency_matrix_graph_model n g 1000000000)
    graph matrix).
  Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
  Intros rg_2 result_matrix_2.
  assert (Hresult_mst : return_is_mst g rg_2).
  {
    match goal with
    | Hsafe : safeExec (prim_state_graph_matches rg_2) (return tt)
        (result_state (initStPred g src)
          (Prim2 g)),
      Henv : PrimEnv g src |- _ =>
        unfold safeExec, safe in Hsafe;
        destruct Hsafe as [sigma [Hgraph Hsafe]];
        rewrite wp_ret in Hsafe;
        sets_unfold in Hsafe;
        unfold result_state in Hsafe;
        destruct Hsafe as [s0 [Hinit Hrun]];
        pose proof (Prim2_correct_concrete
          g src Henv) as Hhoare;
        unfold Hoare in Hhoare;
        specialize (Hhoare s0 tt sigma Hinit Hrun);
        unfold prim_state_graph_matches in Hgraph;
        rewrite <- Hgraph;
        exact Hhoare
    end.
  }
  Exists rg_2 result_matrix_2.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; exact Hresult_mst);
    try solve [cancel].
Qed.
