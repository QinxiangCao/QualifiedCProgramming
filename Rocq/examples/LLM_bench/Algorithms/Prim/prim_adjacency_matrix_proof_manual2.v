From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_goal.
From SimpleC.EE.LLM_bench.Algorithms.Prim Require Import prim_adjacency_matrix_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib.
Require Import ListLib.Base.Positional.
Local Open Scope sac.

Lemma proof_of_prim_adjacency_matrix_entail_wit_16_1_running : prim_adjacency_matrix_entail_wit_16_1_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited_2 l_lowcost_2 l_edge_parent_2 s.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; auto using min_vertex_in_range_empty; try lia; try int_auto].
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_16_2_running : prim_adjacency_matrix_entail_wit_16_2_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited_2 l_lowcost_2 l_edge_parent_2 s.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; auto using min_vertex_in_range_empty; try lia; try int_auto].
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_17_1_running : prim_adjacency_matrix_entail_wit_17_1_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  Exists l_visited l_lowcost l_edge_parent s_after.
  replace ((i + 1) - 1) with i by lia.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  intro Hremaining.
  eapply unfinished_connected_state_has_candidate_vertex_by_count; eauto.
  - exact (prim_connected _ _ PreH11).
  - exists src. exact (proj1 PreH17).
  - lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_17_2_running : prim_adjacency_matrix_entail_wit_17_2_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  Exists l_visited l_lowcost l_edge_parent s_after.
  replace ((i + 1) - 1) with i by lia.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  intro Hremaining.
  eapply unfinished_connected_state_has_candidate_vertex_by_count; eauto.
  - exact (prim_connected _ _ PreH11).
  - exists src. exact (proj1 PreH17).
  - lia.
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_18_1_running : prim_adjacency_matrix_entail_wit_18_1_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  Exists l_visited_2 l_lowcost_2 l_edge_parent_2 s.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + reflexivity.
    + eapply Prim2_loop_finish; eauto.
      exact (prim_graph_valid _ _ PreH8).
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_18_2_running : prim_adjacency_matrix_entail_wit_18_2_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (GraphMatrixPtr.store_graph_model n (prim_adjacency_matrix_graph_model n g 1000000000) graph matrix).
  Intros_p Hmodel.
  Exists l_visited_2 l_lowcost_2 l_edge_parent_2 s.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + reflexivity.
    + eapply Prim2_loop_finish; eauto.
      exact (prim_graph_valid _ _ PreH8).
Qed.

Lemma proof_of_prim_adjacency_matrix_entail_wit_19_running : prim_adjacency_matrix_entail_wit_19_running.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l_visited l_lowcost l_edge_parent s.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite lowcost_prefix_sum_snoc by lia. congruence.
Qed.

Lemma proof_of_prim_adjacency_matrix_return_wit_1_running : prim_adjacency_matrix_return_wit_1_running.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
	  assert (Hi_eq : i = n) by lia.
	  subst i.
  prop_apply_p (@graph_matrix_lib.GraphMatrixPtr.store_graph_model n
    (prim_adjacency_matrix_graph_model n g 1000000000)
    graph matrix).
  Intros_p Hgraph_model.
  unfold prim_adjacency_matrix_graph_model in Hgraph_model.
	  assert (Hprefix_full :
	    lowcost_prefix_sum n l_lowcost =
	    graph_total_weight s.(Prim.graph_in_state)).
  {
    eapply lowcost_prefix_sum_full_state.
    - exact Hgraph_model.
    - exact PreH10.
    - exact PreH12.
    - exact PreH15.
  }
  assert (Hresult_weight :
    prim_result_weight s.(Prim.graph_in_state) ret).
  {
    unfold prim_result_weight.
    rewrite <- Hprefix_full.
    exact PreH4.
  }
  assert (Hresult_range :
    prim_result_weight_in_int64_range s.(Prim.graph_in_state)).
  {
    unfold prim_result_weight_in_int64_range.
    rewrite <- Hprefix_full.
    assert (Hprefix_bound :
	      0 <= lowcost_prefix_sum n l_lowcost <=
        n * 1000000000).
	    {
	      apply lowcost_prefix_sum_bound; try lia.
	      intros v Hv.
	      rewrite <- ZRange.In_Zrange in Hv.
	      apply PreH16.
      assert (Hv_graph : In v (graph_vertices g)).
      { eapply adjacency_matrix_vertex_in_graph; eauto; lia. }
      exact (proj1 (proj1 PreH14 v Hv_graph)).
	    }
    destruct PreH8 as [_ Htotal_bound].
    split; lia.
  }
  Exists s.(Prim.graph_in_state).
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; eapply safeExec_conseq; [exact PreH17 |]; intros st Hst; unfold prim_state_is in Hst; subst st; unfold prim_state_graph_matches; reflexivity);
    try (dump_pre_spatial; exact Hresult_weight);
    try (dump_pre_spatial; exact Hresult_range);
    try (dump_pre_spatial; unfold prim_state_graph_matches; reflexivity);
    try (dump_pre_spatial; lia);
    try solve [cancel].
Qed.

Lemma proof_of_prim_adjacency_matrix_low_level_spec_entail_high_level_spec : prim_adjacency_matrix_low_level_spec_entail_high_level_spec.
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
  Intros rg_2.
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
  Exists rg_2.
  repeat (split_pure_spatial || split_pures);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; exact Hresult_mst);
    try solve [cancel].
Qed.
