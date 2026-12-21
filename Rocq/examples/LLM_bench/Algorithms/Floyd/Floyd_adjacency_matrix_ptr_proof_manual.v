From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Floyd Require Import Floyd_adjacency_matrix_ptr_c_program.
#[local] Existing Instance Floyd_adjacency_matrix_ptr_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.Floyd Require Import Floyd_adjacency_matrix_ptr_goal.
From SimpleC.EE.LLM_bench.Algorithms.Floyd Require Import Floyd_adjacency_matrix_ptr_proof_auto.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
Require Import Algorithms.Floyd.Floyd.
Require Import SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_lib.
Import FloydGraph.
Import FloydAdjacencyMatrix2Darray.
Local Open Scope sac.

Lemma proof_of_floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_1 : floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_2 : floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH23 i k ltac:(lia)) as Hik.
  pose proof (PreH23 k j ltac:(lia)) as Hkj.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_safety_wit_6 : floyd_adjacency_matrix_ptr_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_1 : floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_2 : floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH25 i k ltac:(lia)) as Hik.
  pose proof (PreH25 k j ltac:(lia)) as Hkj.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_safety_wit_7 : floyd_adjacency_matrix_ptr_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_1 : floyd_adjacency_matrix_ptr_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists dist0.
  unfold GraphMatrixPtr.store_graph.
  Intros_p Hmodel.
  destruct Hmodel as [Hg [Hshape Hvalues]].
  pose proof PreH1 as Hsize.
  destruct Hsize as [_ Hbounds].
  unfold valid_size, FloydGraph.max_vertices in Hbounds.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r c Hrc.
      eapply matrix_values_safe_Znth_default; eauto.
    + split; assumption.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_2_split_goal_1 : floyd_adjacency_matrix_ptr_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_k_from in PreH8 at 1.
  prog_nf in PreH8.
  rewrite range_iter_unfold in PreH8.
  prog_nf in PreH8.
  safe_choice_l PreH8; try lia.
  safe_equiv.
  apply bind_equiv; [reflexivity | intros []; reflexivity].
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_2 : floyd_adjacency_matrix_ptr_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_3_split_goal_1 : floyd_adjacency_matrix_ptr_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_i_k_from in PreH10 at 1.
  prog_nf in PreH10.
  unfold floyd_i_from in PreH10 at 1.
  prog_nf in PreH10.
  rewrite range_iter_unfold in PreH10.
  prog_nf in PreH10.
  safe_choice_l PreH10; try lia.
  safe_equiv.
  apply bind_equiv; [reflexivity | intros []; reflexivity].
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_3 : floyd_adjacency_matrix_ptr_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_1 : floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FloydAdjacencyMatrix2Darray.matrix_shape, FloydGraph.matrix_shape,
    FloydGraph.max_vertices in PreH14.
  destruct PreH14 as [Hlen Hrows].
  rewrite (Znth_indep dist_j k inhabitant nil) by lia.
  rewrite Hrows by lia. lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_2 : floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FloydAdjacencyMatrix2Darray.matrix_shape, FloydGraph.matrix_shape,
    FloydGraph.max_vertices in PreH14.
  destruct PreH14 as [Hlen Hrows].
  rewrite (Znth_indep dist_j k inhabitant nil) by lia.
  rewrite Hrows by lia. lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_3 : floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold FloydAdjacencyMatrix2Darray.matrix_shape, FloydGraph.matrix_shape,
    FloydGraph.max_vertices in PreH14.
  destruct PreH14 as [Hlen Hrows].
  rewrite (Znth_indep dist_j i inhabitant nil) by lia.
  rewrite Hrows by lia. lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_4 : floyd_adjacency_matrix_ptr_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_3.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_5 : floyd_adjacency_matrix_ptr_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists dist_j.
  split_pure_spatial.
  - sep_apply_r_atomic (GraphMatrixPtr.store_graph_intro 10 matrix_rows_model dist dist_j PreH1).
    pose proof (IntPtrArray2.missing_i_merge_to_full dist k 10 row_k_ptr dist_j
      (Znth k dist_j inhabitant) ltac:(lia)) as Hmerge.
    rewrite replace_Znth_Znth in Hmerge by
      (unfold matrix_shape, FloydGraph.matrix_shape, FloydGraph.max_vertices in PreH23; lia).
    change IntPtrArray2.ElemArray.full with IntArray.full in Hmerge.
    sep_apply_r_atomic Hmerge.
    cancel (IntArray.full row_k_ptr (Zlength (Znth k dist_j inhabitant))
      (Znth k dist_j inhabitant)).
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_6 : floyd_adjacency_matrix_ptr_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  pose proof (IntArray.missing_i_merge_to_full row_ptr k
    (Zlength (Znth i dist_j (@inhabitant _ H0)))
    (Znth k (Znth i dist_j (@inhabitant _ H0)) 0)
    (Znth i dist_j (@inhabitant _ H0)) ltac:(lia)) as Hcell.
  sep_apply_l_atomic Hcell.
  rewrite replace_Znth_Znth by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    dist i 10 row_ptr dist_j (Znth i dist_j (@inhabitant _ H0)) ltac:(lia)) as Hrow.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i dist_j (@inhabitant _ H0))) (Znth i dist_j (@inhabitant _ H0))) with
    (IntArray.full row_ptr (Zlength (Znth i dist_j (@inhabitant _ H0)))
      (Znth i dist_j (@inhabitant _ H0))) in Hrow.
  rewrite replace_Znth_Znth in Hrow by lia.
  Exists dist_j.
  split_pure_spatial.
  - sep_apply_r_atomic (GraphMatrixPtr.store_graph_intro 10 matrix_rows_model dist dist_j PreH1).
    sep_apply_r_atomic Hrow.
    cancel (IntPtrArray2.missing_i dist 10 i row_ptr dist_j).
    cancel (IntArray.full row_ptr (Zlength (Znth i dist_j (@inhabitant _ H0)))
      (Znth i dist_j (@inhabitant _ H0))).
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_7 : floyd_adjacency_matrix_ptr_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  pose proof (IntArray.missing_i_merge_to_full row_ptr j
    (Zlength (Znth i dist_j (@inhabitant _ H0)))
    (Znth j (Znth i dist_j (@inhabitant _ H0)) 0)
    (Znth i dist_j (@inhabitant _ H0)) ltac:(lia)) as Hcell.
  sep_apply_l_atomic Hcell.
  rewrite replace_Znth_Znth by lia.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    dist i 10 row_ptr dist_j (Znth i dist_j (@inhabitant _ H0)) ltac:(lia)) as Hrow.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i dist_j (@inhabitant _ H0))) (Znth i dist_j (@inhabitant _ H0))) with
    (IntArray.full row_ptr (Zlength (Znth i dist_j (@inhabitant _ H0)))
      (Znth i dist_j (@inhabitant _ H0))) in Hrow.
  rewrite replace_Znth_Znth in Hrow by lia.
  Exists dist_j.
  split_pure_spatial.
  - sep_apply_r_atomic (GraphMatrixPtr.store_graph_intro 10 matrix_rows_model dist dist_j PreH1).
    sep_apply_r_atomic Hrow.
    cancel (IntPtrArray2.missing_i dist 10 i row_ptr dist_j).
    cancel (IntArray.full row_ptr (Zlength (Znth i dist_j (@inhabitant _ H0)))
      (Znth i dist_j (@inhabitant _ H0))).
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_1 : floyd_adjacency_matrix_ptr_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  Exists (replace_Znth i (replace_Znth j (dik + dkj)
    (Znth i dist_j inhabitant)) dist_j).
  unfold GraphMatrixPtr.store_graph, GraphMatrixPtr.matrix_rep,
    GraphMatrixPtr.Core.matrix_rep.
  split_pure_spatial.
  - change GraphMatrixPtr.Core.CellPtrArray2.full with IntPtrArray2.full.
    pose proof (IntArray.missing_i_merge_to_full row_ptr j
      (Zlength (Znth i dist_j inhabitant)) (dik + dkj)
      (Znth i dist_j inhabitant)) as Hcell.
    specialize (Hcell ltac:(lia)).
    sep_apply_l_atomic Hcell.
    pose proof (IntPtrArray2.missing_i_merge_to_full dist i 10
      row_ptr dist_j (replace_Znth j (dik + dkj)
        (Znth i dist_j inhabitant)) ltac:(lia)) as Hmerge.
    change IntPtrArray2.ElemArray.full with IntArray.full in Hmerge.
    rewrite Zlength_replace_Znth in Hmerge.
    sep_apply_r_atomic Hmerge.
    cancel (IntPtrArray2.missing_i dist 10 i row_ptr dist_j).
    cancel (IntArray.full row_ptr (Zlength (Znth i dist_j inhabitant))
      (replace_Znth j (dik + dkj) (Znth i dist_j inhabitant))).
    cancel.
  - unfold floyd_j_i_k_from in PreH27 at 1.
    prog_nf in PreH27.
    unfold floyd_j_from in PreH27 at 1.
    prog_nf in PreH27.
    rewrite range_iter_unfold in PreH27.
    prog_nf in PreH27.
    safe_choice_l PreH27; try lia.
    subst dik dkj dij.
    edestruct (floyd_update_matrix_bridge dist_j i j k n
      inhabitant g X)
      as [Hvalues [Hshape Hexec]];
      try eassumption; try (unfold FloydGraph.max_vertices, FloydGraph.infinity; lia).
    split_pures; dump_pre_spatial.
    all: unfold matrix_rows_model.
    all: repeat first [assumption | apply conj | lia].
    all: try (intros r c Hrc;
      eapply matrix_values_safe_Znth_default;
      [exact Hshape | exact Hvalues | exact Hrc]).
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_2_split_goal_1 : floyd_adjacency_matrix_ptr_entail_wit_8_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_j_i_k_from in PreH24 at 1.
  prog_nf in PreH24.
  unfold floyd_j_from in PreH24 at 1.
  prog_nf in PreH24.
  rewrite range_iter_unfold in PreH24.
  safe_choice_l PreH24; try lia.
  eapply (floyd_no_update_matrix_bridge dist_j i j k n inhabitant); try eassumption; try lia.
  left.
  rewrite <- PreH20.
  change FloydGraph.infinity with 1000000000.
  exact PreH1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_2 : floyd_adjacency_matrix_ptr_entail_wit_8_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_2_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_3_split_goal_1 : floyd_adjacency_matrix_ptr_entail_wit_8_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_j_i_k_from in PreH23 at 1.
  prog_nf in PreH23.
  unfold floyd_j_from in PreH23 at 1.
  prog_nf in PreH23.
  rewrite range_iter_unfold in PreH23.
  safe_choice_l PreH23; try lia.
  eapply (floyd_no_update_matrix_bridge dist_j i j k n inhabitant); try eassumption; try lia.
  right; left.
  rewrite <- PreH20.
  change FloydGraph.infinity with 1000000000.
  exact PreH1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_3 : floyd_adjacency_matrix_ptr_entail_wit_8_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_3_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_4_split_goal_1 : floyd_adjacency_matrix_ptr_entail_wit_8_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_j_i_k_from in PreH25 at 1.
  prog_nf in PreH25.
  unfold floyd_j_from in PreH25 at 1.
  prog_nf in PreH25.
  rewrite range_iter_unfold in PreH25.
  safe_choice_l PreH25; try lia.
  eapply (floyd_no_update_matrix_bridge dist_j i j k n inhabitant); try eassumption; try lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_4 : floyd_adjacency_matrix_ptr_entail_wit_8_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_4_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_9_split_goal_1 : floyd_adjacency_matrix_ptr_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = n) by lia.
  subst j.
  unfold floyd_j_i_k_from in PreH12 at 1.
  prog_nf in PreH12.
  unfold floyd_j_from in PreH12 at 1.
  prog_nf in PreH12.
  rewrite range_iter_unfold in PreH12.
  prog_nf in PreH12.
  safe_choice_r PreH12.
  exact PreH12.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_9 : floyd_adjacency_matrix_ptr_entail_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_9_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_10_split_goal_1 : floyd_adjacency_matrix_ptr_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  unfold floyd_i_k_from in PreH10 at 1.
  prog_nf in PreH10.
  unfold floyd_i_from in PreH10 at 1.
  prog_nf in PreH10.
  rewrite range_iter_unfold in PreH10.
  prog_nf in PreH10.
  safe_choice_r PreH10.
  exact PreH10.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_entail_wit_10 : floyd_adjacency_matrix_ptr_entail_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_ptr_entail_wit_10_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_return_wit_1_split_goal_1 : floyd_adjacency_matrix_ptr_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (k = n) by lia.
  subst k.
  unfold floyd_k_from in PreH8 at 1.
  prog_nf in PreH8.
  rewrite range_iter_unfold in PreH8.
  prog_nf in PreH8.
  safe_choice_r PreH8.
  exact PreH8.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_return_wit_1 : floyd_adjacency_matrix_ptr_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_ptr_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec : floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GraphMatrixPtr.store_graph.
  Intros_p Hmodel.
  Exists g dist0
    (fun (_ : unit) s => floyd_shortest_state g s).
  split_pure_spatial.
  - cancel (GraphMatrixPtr.matrix_rep 10 dist dist0).
    apply derivable1_wand_sepcon_adjoint.
    Intros rows.
    match goal with Hr : safeExec _ _ _ |- _ => rename Hr into Hreturn end.
    match goal with Hr : matrix_rows_model rows |- _ => rename Hr into Hrows end.
    Exists rows.
    split_pure_spatial.
    + cancel (GraphMatrixPtr.matrix_rep 10 dist rows).
    + split_pures; dump_pre_spatial.
      * destruct Hrows as [Hshape Hvalues].
        apply safeExec_ret in Hreturn as [s [Hstate Hshortest]].
        split; [exact Hshape |].
        split; [exact Hvalues |].
        exists s. split; assumption.
      * exact Hrows.
  - split_pures; dump_pre_spatial.
    + exact H.
    + destruct Hmodel as [Hmatrix [Hshape Hvalues]].
      pose proof (matrix_model_nonnegative_edges
        g dist0 Hmatrix Hvalues) as Hedges.
      pose proof (floyd_nonnegative_edges_no_negative_cycle
        g Hedges) as Hcycles.
      pose proof (proj1 Hmatrix) as Hwf.
      pose proof (floyd_indexed_program_Hoare_correct
        g n Hwf Hcycles H) as Hcorrect.
      unfold safeExec.
      exists (state_of_matrix dist0).
      split.
      * apply state_of_matrix_model__spec_result. exact Hvalues.
      * unfold safe. sets_unfold.
        intros a s Hrun.
        eapply Hcorrect; [exact H0 | exact Hrun].
    + exact Hmodel.
Qed.

