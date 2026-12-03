From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Floyd Require Import Floyd_adjacency_matrix_2Darray_goal.
From SimpleC.EE.LLM_bench.Algorithms.Floyd Require Import Floyd_adjacency_matrix_2Darray_proof_auto.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
Require Import Algorithms.Floyd.Floyd.
Require Import SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_lib.
Import FloydGraph.
Import FloydAdjacencyMatrix2Darray.
Local Open Scope sac.

Lemma proof_of_floyd_adjacency_matrix_2Darray_safety_wit_6_split_goal_1 : floyd_adjacency_matrix_2Darray_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_safety_wit_6_split_goal_2 : floyd_adjacency_matrix_2Darray_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH14 i k ltac:(lia)) as Hik.
  pose proof (PreH14 k j ltac:(lia)) as Hkj.
  int_auto.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_safety_wit_6 : floyd_adjacency_matrix_2Darray_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_2Darray_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_floyd_adjacency_matrix_2Darray_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_safety_wit_7_split_goal_1 : floyd_adjacency_matrix_2Darray_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_safety_wit_7_split_goal_2 : floyd_adjacency_matrix_2Darray_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH15 i k ltac:(lia)) as Hik.
  pose proof (PreH15 k j ltac:(lia)) as Hkj.
  int_auto.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_safety_wit_7 : floyd_adjacency_matrix_2Darray_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_floyd_adjacency_matrix_2Darray_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_floyd_adjacency_matrix_2Darray_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_1 : floyd_adjacency_matrix_2Darray_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold GraphMatrixFlat.store_graph.
  Intros_p Hmodel.
  destruct Hmodel as [_ [Hshape Hsafe]].
  Exists dist0.
  pose proof PreH1 as Hsize.
  unfold graph_has_size, valid_size, FloydGraph.max_vertices in Hsize.
  destruct Hsize as [_ Hsize].
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r c Hrc.
      eapply matrix_values_safe_Znth_default; eauto.
    + split; assumption.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_2_split_goal_1 : floyd_adjacency_matrix_2Darray_entail_wit_2_split_goal_1.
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

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_2 : floyd_adjacency_matrix_2Darray_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_2Darray_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_3_split_goal_1 : floyd_adjacency_matrix_2Darray_entail_wit_3_split_goal_1.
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

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_3 : floyd_adjacency_matrix_2Darray_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_2Darray_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_1 : floyd_adjacency_matrix_2Darray_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (replace_Znth i (replace_Znth j (Znth k (Znth i dist_j inhabitant) 0 + Znth j (Znth k dist_j inhabitant) 0) (Znth i dist_j inhabitant)) dist_j).
  unfold GraphMatrixFlat.store_graph, GraphMatrixFlat.matrix_rep,
    GraphMatrixFlat.Core.matrix_rep.
  split_pure_spatial.
  - change GraphMatrixFlat.Core.CellArray2.full with IntArray2.full.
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
      try eassumption; try (unfold FloydGraph.max_vertices, FloydGraph.infinity; lia).
    split_pures; dump_pre_spatial.
    all: repeat first [assumption | apply conj | lia].
    all: try (intros r c Hrc;
      eapply matrix_values_safe_Znth_default;
      [exact Hshape | exact Hvalues | exact Hrc]).
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_2 : floyd_adjacency_matrix_2Darray_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists dist_j.
  unfold GraphMatrixFlat.store_graph, GraphMatrixFlat.matrix_rep,
    GraphMatrixFlat.Core.matrix_rep.
  split_pure_spatial.
  - change GraphMatrixFlat.Core.CellArray2.full with IntArray2.full.
    cancel.
  - unfold floyd_j_i_k_from in PreH15 at 1.
    prog_nf in PreH15.
    unfold floyd_j_from in PreH15 at 1.
    prog_nf in PreH15.
    rewrite range_iter_unfold in PreH15.
    prog_nf in PreH15.
    safe_choice_l PreH15; try lia.
    apply (floyd_no_update_matrix_bridge dist_j i j k n
      inhabitant g X) in PreH15;
      try assumption; try (unfold FloydGraph.max_vertices, FloydGraph.infinity; lia).
    + split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_3 : floyd_adjacency_matrix_2Darray_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists dist_j.
  unfold GraphMatrixFlat.store_graph, GraphMatrixFlat.matrix_rep,
    GraphMatrixFlat.Core.matrix_rep.
  split_pure_spatial.
  - change GraphMatrixFlat.Core.CellArray2.full with IntArray2.full.
    cancel.
  - unfold floyd_j_i_k_from in PreH14 at 1.
    prog_nf in PreH14.
    unfold floyd_j_from in PreH14 at 1.
    prog_nf in PreH14.
    rewrite range_iter_unfold in PreH14.
    prog_nf in PreH14.
    safe_choice_l PreH14; try lia.
    apply (floyd_no_update_matrix_bridge dist_j i j k n
      inhabitant g X) in PreH14;
      try assumption; try (unfold FloydGraph.max_vertices, FloydGraph.infinity; lia).
    + split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_4 : floyd_adjacency_matrix_2Darray_entail_wit_4_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists dist_j.
  unfold GraphMatrixFlat.store_graph, GraphMatrixFlat.matrix_rep,
    GraphMatrixFlat.Core.matrix_rep.
  split_pure_spatial.
  - change GraphMatrixFlat.Core.CellArray2.full with IntArray2.full.
    cancel.
  - unfold floyd_j_i_k_from in PreH16 at 1.
    prog_nf in PreH16.
    unfold floyd_j_from in PreH16 at 1.
    prog_nf in PreH16.
    rewrite range_iter_unfold in PreH16.
    prog_nf in PreH16.
    safe_choice_l PreH16; try lia.
    apply (floyd_no_update_matrix_bridge dist_j i j k n
      inhabitant g X) in PreH16;
      try assumption; try (unfold FloydGraph.max_vertices, FloydGraph.infinity; lia).
    + split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_5_split_goal_1 : floyd_adjacency_matrix_2Darray_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_j_i_k_from in PreH12 at 1.
  prog_nf in PreH12.
  unfold floyd_j_from in PreH12 at 1.
  prog_nf in PreH12.
  rewrite range_iter_unfold in PreH12.
  prog_nf in PreH12.
  safe_choice_r PreH12.
  unfold floyd_i_k_after in PreH12. prog_nf in PreH12. exact PreH12.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_5 : floyd_adjacency_matrix_2Darray_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_2Darray_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_6_split_goal_1 : floyd_adjacency_matrix_2Darray_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_i_k_from in PreH10 at 1.
  prog_nf in PreH10.
  unfold floyd_i_from in PreH10 at 1.
  prog_nf in PreH10.
  rewrite range_iter_unfold in PreH10.
  prog_nf in PreH10.
  safe_choice_r PreH10.
  unfold floyd_k_after in PreH10. prog_nf in PreH10. exact PreH10.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_entail_wit_6 : floyd_adjacency_matrix_2Darray_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_2Darray_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_return_wit_1_split_goal_1 : floyd_adjacency_matrix_2Darray_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold floyd_k_from in PreH8 at 1.
  prog_nf in PreH8.
  rewrite range_iter_unfold in PreH8.
  prog_nf in PreH8.
  safe_choice_r PreH8.
  exact PreH8.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_return_wit_1 : floyd_adjacency_matrix_2Darray_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_floyd_adjacency_matrix_2Darray_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec : floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rename H into Hsize.
  rename H0 into Hinitial_state.
  unfold FloydAdjacencyMatrix2Darray.floyd_init_matrix in Hinitial_state.
  sep_apply (@GraphMatrixFlat.store_graph_elim
    10 (FloydAdjacencyMatrix2Darray.graph_matrix_model g)
    dist dist0).
  Intros_p Hgraph_model.
  unfold FloydAdjacencyMatrix2Darray.graph_matrix_model in Hgraph_model.
  destruct Hgraph_model as
    [Hmatrix_model [Hmatrix_shape Hmatrix_values_safe]].
  pose proof
    (FloydAdjacencyMatrix2Darray.matrix_model_nonnegative_edges
      g dist0
      Hmatrix_model Hmatrix_values_safe)
    as Hnonnegative_edges.
  pose proof
    (FloydAdjacencyMatrix2Darray.floyd_nonnegative_edges_no_negative_cycle
      g Hnonnegative_edges)
    as Hno_negative_cycle.
  set (X_low_level_spec :=
    result_state (FloydAdjacencyMatrix2Darray.floyd_initial_state
      g)
      (FloydAdjacencyMatrix2Darray.floyd_indexed_program
        g n)).
  assert (Hstate_model_initial:
    FloydAdjacencyMatrix2Darray.state_model dist0
      (FloydAdjacencyMatrix2Darray.state_of_matrix dist0)).
  {
    intros u v Hu Hv.
    pose proof Hmatrix_values_safe u v Hu Hv as Hsafe.
    unfold FloydAdjacencyMatrix2Darray.state_model.
    change (@Algorithms.Floyd.Floyd.dist Z
      (FloydAdjacencyMatrix2Darray.state_of_matrix dist0)
      (u, v)) with
      (FloydAdjacencyMatrix2Darray.matrix_distance
        dist0 u v).
    unfold FloydAdjacencyMatrix2Darray.matrix_distance,
      FloydGraph.matrix_distance, FloydGraph.cell_as_distance,
      FloydAdjacencyMatrix2Darray.abstract_distance_nonnegative,
      FloydAdjacencyMatrix2Darray.distance_as_observed_cell.
    unfold FloydAdjacencyMatrix2Darray.physical_cell in Hsafe |- *.
    set (cell := Znth v (Znth u dist0 nil)
      FloydGraph.infinity).
    destruct (Z.eq_dec cell FloydGraph.infinity) as [Heq | Hneq].
    - split; [exact I | exact Heq].
    - split.
      + lia.
      + destruct (Z_lt_dec cell FloydGraph.infinity) as [_ | Hge].
        * reflexivity.
        * lia.
  }
  Exists g dist0 X_low_level_spec.
  split_pure_spatial.
  - assert (Hgraph_rows_model:
      FloydAdjacencyMatrix2Darray.graph_matrix_model
        g dist0).
    {
      unfold FloydAdjacencyMatrix2Darray.graph_matrix_model.
      split; [exact Hmatrix_model |].
      split; [exact Hmatrix_shape | exact Hmatrix_values_safe].
    }
    sep_apply (@GraphMatrixFlat.store_graph_intro
      10 (FloydAdjacencyMatrix2Darray.graph_matrix_model g)
      dist dist0 Hgraph_rows_model).
    cancel (GraphMatrixFlat.store_graph
      10 (FloydAdjacencyMatrix2Darray.graph_matrix_model g)
      dist dist0).
    apply derivable1_wand_sepcon_adjoint.
    Intros dist1_2.
    Exists dist1_2.
    prop_apply (@GraphMatrixFlat.store_graph_model
      10
      FloydAdjacencyMatrix2Darray.matrix_rows_model
      dist dist1_2).
    Intros.
    rename H into Hret.
    rename H0 into Hmatrix_rows.
    unfold FloydAdjacencyMatrix2Darray.matrix_rows_model in Hmatrix_rows.
    destruct Hmatrix_rows as [Hshape_final Hvalues_final].
    assert (Hshortest:
      FloydAdjacencyMatrix2Darray.floyd_shortest_matrix
        g dist1_2).
    {
      split; [exact Hshape_final | split; [exact Hvalues_final |]].
      apply safeExec_ret in Hret as
        (s_final & Hmodel_final & Hresult).
      unfold X_low_level_spec, result_state in Hresult.
      sets_unfold in Hresult.
      destruct Hresult as (s_initial & Hinitial & Hrun).
      exists s_final.
      split; [exact Hmodel_final |].
      assert (Hgraph_wf: FloydGraph.graph_wf g) by
        (unfold FloydAdjacencyMatrix2Darray.graph_has_size,
          FloydAdjacencyMatrix2Darray.valid_size,
          FloydGraph.graph_wf in Hsize |- *; lia).
      pose proof
        (floyd_indexed_program_Hoare_correct
          g n Hgraph_wf Hno_negative_cycle Hsize)
        as Hcorrect.
      unfold Hoare in Hcorrect.
      exact (Hcorrect s_initial tt s_final Hinitial Hrun).
    }
    split_pure_spatial.
    + cancel (GraphMatrixFlat.store_graph
        10
        FloydAdjacencyMatrix2Darray.matrix_rows_model
        dist dist1_2).
    + dump_pre_spatial.
      exact Hshortest.
  - repeat (split_pure_spatial || split_pures);
      dump_pre_spatial; auto; try lia.
    unfold X_low_level_spec, safeExec, safe, result_state.
    eexists; split; [exact Hstate_model_initial |].
    sets_unfold; intros ? ? ?; eauto.
Qed.

