From SimpleC.Verification Require Import VCPrelude.
From Stdlib Require Import Classical_Prop.
From SimpleC.EE.LLM_bench.Algorithms.Dijkstra Require Import Dijkstra_linked_forward_star_decrease_key_goal.
From SimpleC.EE.LLM_bench.Algorithms.Dijkstra Require Import Dijkstra_linked_forward_star_decrease_key_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Require Import Algorithms.Dijkstra.Dijkstra.
From GraphLib Require Import Zweight.
Require Import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_lib.
Import DijkstraGraph.
Import DijkstraLinkedForwardStar.
Import DijkstraDecreaseKey.
Local Open Scope sac.


Lemma proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_1 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof
    (graph_has_size_vertex_valid_bounds
      g vertex_count0 source PreH7 PreH8)
    as ((Hvertex_count_pos & _) & _).
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_2 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (graph_has_size_bounds g vertex_count0 PreH7)
    as Hvertex_count_bounds.
  dump_pre_spatial.
  unfold DijkstraGraph.max_vertices in *; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_3 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof
    (graph_has_size_vertex_valid_bounds
      g vertex_count0 source PreH7 PreH8)
    as (_ & Hsource_bounds).
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_4 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof
    (graph_has_size_vertex_valid_bounds
      g vertex_count0 source PreH7 PreH8)
    as (_ & Hsource_bounds).
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_2.
  - Goal_apply proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_3.
  - Goal_apply proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_4.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_1 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (graph_has_size_vertex_valid_bounds
    g vertex_count0 source PreH10 PreH11)
    as ((Hvertex_pos & Hvertex_upper) & (Hsource_nonneg & Hsource_upper)).
  unfold DijkstraGraph.max_vertices in Hvertex_upper.
  LLM_pre_process ltac:(lia || nia || int_auto); lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_2 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (graph_has_size_vertex_valid_bounds
    g vertex_count0 source PreH10 PreH11)
    as ((Hvertex_pos & Hvertex_upper) & (Hsource_nonneg & Hsource_upper)).
  unfold DijkstraGraph.max_vertices in Hvertex_upper.
  LLM_pre_process ltac:(lia || nia || int_auto); lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_2.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec : dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec.
Proof.
  LLM_pre_process ltac:(int_auto).
  rename H into Hsize_high_level_spec.
  rename H0 into Hsource_valid_high_level_spec.
  rename H1 into Hnonnegative_high_level_spec.
  rename H2 into Hno_overflow_high_level_spec.
  rename H3 into Hheap_capacity_pos_high_level_spec.
  rename H4 into Hheap_capacity_max_high_level_spec.
  rename H5 into Hedge_capacity_high_level_spec.
  rename H6 into Hedge_count_nonnegative_high_level_spec.
  rename H7 into Hedge_count_bound_high_level_spec.
  rename H8 into Hdist_shape_high_level_spec.
  sep_apply (@GraphForwardStar.store_graph_elim_with_size
    g vertex_count0 edge_count
    head to weight next Hsize_high_level_spec).
  Intros head_values_high_level_spec to_values_high_level_spec
    weight_values_high_level_spec next_values_high_level_spec.
  match goal with
  | H : forward_star_model g edge_count
          head_values_high_level_spec to_values_high_level_spec
          weight_values_high_level_spec next_values_high_level_spec |- _ =>
      rename H into Hforward_star_high_level_spec
  end.
  set (X_low_level_spec :=
    result_state (eq (initial_state source))
      (dijkstra_dk_lfs_program source
        head_values_high_level_spec to_values_high_level_spec
        weight_values_high_level_spec next_values_high_level_spec)).
  assert (Hsafe_first :
    safeExec (eq (initial_state source))
      (dijkstra_dk_lfs_program source
        head_values_high_level_spec to_values_high_level_spec
        weight_values_high_level_spec next_values_high_level_spec)
      X_low_level_spec).
  {
    unfold X_low_level_spec.
    apply safeExec_result_state.
    exists (initial_state source).
    reflexivity.
  }
  assert (Hinitial_refines :
    dijkstra_dk_lfs_initial_refines g source
      head_values_high_level_spec to_values_high_level_spec
      weight_values_high_level_spec next_values_high_level_spec
      X_low_level_spec).
  {
    unfold dijkstra_dk_lfs_initial_refines.
    split; [exact Hsafe_first | exact Hno_overflow_high_level_spec].
  }
  Exists g head_values_high_level_spec
    to_values_high_level_spec weight_values_high_level_spec
    next_values_high_level_spec dist0
    X_low_level_spec.
  split_pure_spatial.
  - cancel (IntArray.full head vertex_count0
      head_values_high_level_spec);
    cancel (IntArray.full to edge_count
      to_values_high_level_spec);
    cancel (IntArray.full weight edge_count
      weight_values_high_level_spec);
    cancel (IntArray.full next edge_count
      next_values_high_level_spec);
    cancel (IntArray.full dist 10 dist0).
    apply derivable1_wand_sepcon_adjoint.
    Intros visited_out dist_out_2.
    assert (Hsafe_dist :
      safeExec (graph_dist_model g dist_out_2)
        (return tt) X_low_level_spec).
    {
      eapply safeExec_conseq.
      - match goal with
        | Hsafe : safeExec
            (graph_state_model g visited_out dist_out_2)
            (return tt) X_low_level_spec |- _ =>
            exact Hsafe
        end.
      - intros s Hmodel.
        apply graph_state_model_to_graph_dist_model in Hmodel.
        exact Hmodel.
    }
    assert (Hshortest :
      dijkstra_shortest_dist g source dist_out_2).
    {
      unfold X_low_level_spec in Hsafe_dist.
      eapply (dijkstra_dk_lfs_program_correct
        g vertex_count0 edge_count source
        head_values_high_level_spec to_values_high_level_spec
        weight_values_high_level_spec next_values_high_level_spec); eauto.
    }
    Exists dist_out_2.
    split_pure_spatial.
    + sep_apply (@GraphForwardStar.store_graph_intro_with_size
        g vertex_count0 edge_count
        head to weight next
        head_values_high_level_spec to_values_high_level_spec
        weight_values_high_level_spec next_values_high_level_spec
        Hsize_high_level_spec
        Hforward_star_high_level_spec);
      cancel (GraphForwardStar.store_graph
        g edge_count head to weight next);
      cancel (IntArray.full dist 10 dist_out_2).
    + split_pures; dump_pre_spatial; auto.
  - split_pures; dump_pre_spatial; auto.
Qed.
