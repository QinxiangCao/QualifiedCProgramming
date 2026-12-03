From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Floyd Require Import Floyd_adjacency_matrix_goal.
From SimpleC.EE.LLM_bench.Algorithms.Floyd Require Import Floyd_adjacency_matrix_proof_auto.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
Require Import Algorithms.Floyd.Floyd.
Require Import SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_lib.
Import FloydGraph.
Import FloydAdjacencyMatrix2Darray.
Local Open Scope sac.

Lemma proof_of_floyd_adjacency_matrix_safety_wit_6_split_goal_1 : floyd_adjacency_matrix_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_floyd_adjacency_matrix_safety_wit_6_split_goal_2 : floyd_adjacency_matrix_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i k ltac:(lia)) as Hik.
  pose proof (PreH14 k j ltac:(lia)) as Hkj.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_floyd_adjacency_matrix_safety_wit_6 : floyd_adjacency_matrix_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_floyd_adjacency_matrix_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_floyd_adjacency_matrix_safety_wit_7_split_goal_1 : floyd_adjacency_matrix_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_floyd_adjacency_matrix_safety_wit_7_split_goal_2 : floyd_adjacency_matrix_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 i k ltac:(lia)) as Hik.
  pose proof (PreH15 k j ltac:(lia)) as Hkj.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_floyd_adjacency_matrix_safety_wit_7 : floyd_adjacency_matrix_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_floyd_adjacency_matrix_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_1 : floyd_adjacency_matrix_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists dist0.
  unfold GraphMatrixFlat.store_graph.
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

Lemma proof_of_floyd_adjacency_matrix_entail_wit_2_split_goal_1 : floyd_adjacency_matrix_entail_wit_2_split_goal_1.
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

Lemma proof_of_floyd_adjacency_matrix_entail_wit_2 : floyd_adjacency_matrix_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_3_split_goal_1 : floyd_adjacency_matrix_entail_wit_3_split_goal_1.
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

Lemma proof_of_floyd_adjacency_matrix_entail_wit_3 : floyd_adjacency_matrix_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_4_1 : floyd_adjacency_matrix_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (updated := replace_Znth i
    (replace_Znth j
      (Znth k (Znth i dist_j inhabitant) 0 +
       Znth j (Znth k dist_j inhabitant) 0)
      (Znth i dist_j inhabitant)) dist_j).
  Exists updated.
  unfold GraphMatrixFlat.store_graph, GraphMatrixFlat.matrix_rep,
    GraphMatrixFlat.Core.matrix_rep.
  split_pure_spatial.
  - change (GraphMatrixFlat.Core.CellArray2.full dist 10 10 updated)
      with (IntArray2.full dist 10 10 updated).
    cancel.
  - unfold floyd_j_i_k_from in PreH16 at 1.
    prog_nf in PreH16.
    unfold floyd_j_from in PreH16 at 1.
    prog_nf in PreH16.
    rewrite range_iter_unfold in PreH16.
    prog_nf in PreH16.
    safe_choice_l PreH16; try lia.
    edestruct (floyd_update_matrix_bridge dist_j i j k n
      inhabitant g X)
      as [Hvalues [Hshape Hexec]];
      try eassumption; try (unfold FloydGraph.max_vertices; lia).
    split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r c Hrc.
      eapply matrix_values_safe_Znth_default; eauto.
    + split; assumption.
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_4_2 : floyd_adjacency_matrix_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists dist_j.
  unfold GraphMatrixFlat.store_graph, GraphMatrixFlat.matrix_rep,
    GraphMatrixFlat.Core.matrix_rep.
  split_pure_spatial.
  - change (GraphMatrixFlat.Core.CellArray2.full dist 10 10 dist_j)
      with (IntArray2.full dist 10 10 dist_j).
    cancel.
  - unfold floyd_j_i_k_from in PreH15 at 1.
    prog_nf in PreH15.
    unfold floyd_j_from in PreH15 at 1.
    prog_nf in PreH15.
    rewrite range_iter_unfold in PreH15.
    prog_nf in PreH15.
    safe_choice_l PreH15; try lia.
    split_pures; dump_pre_spatial; try assumption; try lia.
    eapply (floyd_no_update_matrix_bridge dist_j i j k n
      inhabitant g X);
      try eassumption; try (unfold FloydGraph.max_vertices; lia).
    left; exact PreH1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_4_3 : floyd_adjacency_matrix_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists dist_j.
  unfold GraphMatrixFlat.store_graph, GraphMatrixFlat.matrix_rep,
    GraphMatrixFlat.Core.matrix_rep.
  split_pure_spatial.
  - change (GraphMatrixFlat.Core.CellArray2.full dist 10 10 dist_j)
      with (IntArray2.full dist 10 10 dist_j).
    cancel.
  - unfold floyd_j_i_k_from in PreH14 at 1.
    prog_nf in PreH14.
    unfold floyd_j_from in PreH14 at 1.
    prog_nf in PreH14.
    rewrite range_iter_unfold in PreH14.
    prog_nf in PreH14.
    safe_choice_l PreH14; try lia.
    split_pures; dump_pre_spatial; try assumption; try lia.
    eapply (floyd_no_update_matrix_bridge dist_j i j k n
      inhabitant g X);
      try eassumption; try (unfold FloydGraph.max_vertices; lia).
    right; left; exact PreH1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_4_4 : floyd_adjacency_matrix_entail_wit_4_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists dist_j.
  unfold GraphMatrixFlat.store_graph, GraphMatrixFlat.matrix_rep,
    GraphMatrixFlat.Core.matrix_rep.
  split_pure_spatial.
  - change (GraphMatrixFlat.Core.CellArray2.full dist 10 10 dist_j)
      with (IntArray2.full dist 10 10 dist_j).
    cancel.
  - unfold floyd_j_i_k_from in PreH16 at 1.
    prog_nf in PreH16.
    unfold floyd_j_from in PreH16 at 1.
    prog_nf in PreH16.
    rewrite range_iter_unfold in PreH16.
    prog_nf in PreH16.
    safe_choice_l PreH16; try lia.
    split_pures; dump_pre_spatial; try assumption; try lia.
    eapply (floyd_no_update_matrix_bridge dist_j i j k n
      inhabitant g X);
      try eassumption; try (unfold FloydGraph.max_vertices; lia).
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_5_split_goal_1 : floyd_adjacency_matrix_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_j_i_k_from in PreH12 at 1.
  prog_nf in PreH12.
  unfold floyd_j_from in PreH12 at 1.
  prog_nf in PreH12.
  rewrite range_iter_unfold in PreH12.
  prog_nf in PreH12.
  safe_choice_r PreH12; try lia.
  exact PreH12.
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_5 : floyd_adjacency_matrix_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_6_split_goal_1 : floyd_adjacency_matrix_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_i_k_from in PreH10 at 1.
  prog_nf in PreH10.
  unfold floyd_i_from in PreH10 at 1.
  prog_nf in PreH10.
  rewrite range_iter_unfold in PreH10.
  prog_nf in PreH10.
  safe_choice_r PreH10; try lia.
  exact PreH10.
Qed.

Lemma proof_of_floyd_adjacency_matrix_entail_wit_6 : floyd_adjacency_matrix_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_return_wit_1_split_goal_1 : floyd_adjacency_matrix_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_k_from in PreH8 at 1.
  prog_nf in PreH8.
  rewrite range_iter_unfold in PreH8.
  prog_nf in PreH8.
  safe_choice_r PreH8; try lia.
  exact PreH8.
Qed.

Lemma proof_of_floyd_adjacency_matrix_return_wit_1 : floyd_adjacency_matrix_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_low_level_spec_entail_high_level_spec : floyd_adjacency_matrix_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GraphMatrixFlat.store_graph.
  Intros_p Hmodel.
  Exists g dist0
    (fun (_ : unit) s => floyd_shortest_state g s).
  split_pure_spatial.
  - cancel (GraphMatrixFlat.matrix_rep 10 dist dist0).
    apply derivable1_wand_sepcon_adjoint.
    Intros rows.
    match goal with Hr : safeExec _ _ _ |- _ => rename Hr into Hreturn end.
    match goal with Hr : matrix_rows_model rows |- _ => rename Hr into Hrows end.
    Exists rows.
    split_pure_spatial.
    + cancel (GraphMatrixFlat.matrix_rep 10 dist rows).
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

