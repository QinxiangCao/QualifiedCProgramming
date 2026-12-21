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

Require Import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_proof_manual1.

#[local] Existing Instance Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_1 : dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_spatial : dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_spatial.
Proof.
  unfold dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_spatial; intros.
  remember 100000 as capacity eqn:Hcapacity.
  replace ((( &( "queue_key" ) ) + (0 * sizeof(INT)))) with ( &( "queue_key" ) ) by lia.
  replace ((( &( "queue_data" ) ) + (0 * sizeof(INT)))) with ( &( "queue_data" ) ) by lia.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("queue_key")) capacity).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("queue_data")) capacity).
  cancel.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_1 : dijkstra_linked_forward_star_decrease_key_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_2_split_goal_1 : dijkstra_linked_forward_star_decrease_key_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  symmetry. apply repeat_Z_tail. lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_2 : dijkstra_linked_forward_star_decrease_key_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_3 : dijkstra_linked_forward_star_decrease_key_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace i with 10 in * by lia.
  Exists (fun _ : Z => False) dist_init partial_map_empty
    (partial_map_add partial_map_empty source 0).
  split_pure_spatial.
  - sepcon_assoc_change; repeat cancel.
    rewrite IntArray.undef_seg_empty; elim_emp.
    replace (( &( "queue_pos" ) ) + 0 * sizeof(INT))
      with ( &( "queue_pos" ) ) by lia.
    unfold store_heap.
    Exists (@nil Z) (@nil Z) (repeat_Z (-1) 10).
    rewrite !IntArray.full_empty.
    split_pure_spatial.
    + cancel (IntArray.undef_seg (( &( "queue_key" ) ) + 0 * sizeof(INT)) 0 100000).
      cancel (IntArray.undef_seg (( &( "queue_data" ) ) + 0 * sizeof(INT)) 0 100000).
      cancel (IntArray.full ( &( "queue_pos" ) ) 10 (repeat_Z (-1) 10)).
    + split_pures; dump_pre_spatial; auto;
        try exact dijkstra_dk_heap_representation_empty.
  - split_pures; dump_pre_spatial; auto; try lia.
    all: try (unfold visited_set_empty; tauto);
      try apply partial_map_empty_absent;
      try (unfold dk_map_queue_push_result; reflexivity).
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_4 : dijkstra_linked_forward_star_decrease_key_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst queue_size queue_map_empty.
  unfold dk_map_queue_push_result in PreH13;
    subst queue_map_initial_after.
  Exists visited_init dist_init (partial_map_add partial_map_empty source 0).
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    + eapply dijkstra_dk_initial_loop_state; eauto.
    + eapply dijkstra_dk_lfs_initial_to_loop_refines; eauto;
        unfold dk_map_queue_push_result; reflexivity.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_5 : dijkstra_linked_forward_star_decrease_key_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct popped as [pop_key pop_data].
  simpl in PreH1, PreH2, PreH3.
  subst key_out_v data_out_v.
  assert (Hpop :
    dk_map_queue_pop_result queue_map
      (partial_map_remove queue_map pop_data) pop_data pop_key).
  {
    unfold dk_map_queue_pop_result, heap_item.
    split; [exact PreH3 | reflexivity].
  }
  pose proof
    (dijkstra_dk_map_pop_result_bounds
      g vertex_count0 source visited_cur
      dist_cur queue_map
      (partial_map_remove queue_map pop_data) pop_data pop_key
      PreH9 PreH12 Hpop)
    as (Hpop_storage & Hpop_vertex_bounds & Hpop_distance_bounds).
  pose proof
    (dijkstra_dk_map_loop_refines_pop
      g source head_values
      to_values weight_values
      next_values visited_cur dist_cur
      queue_map (partial_map_remove queue_map pop_data)
      pop_data pop_key X
      Hpop PreH12 PreH13)
    as Hafter_pop.
  Exists visited_cur dist_cur queue_map
    (partial_map_remove queue_map pop_data).
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
    unfold item_data; simpl; cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    all: unfold storage_index, DijkstraGraph.max_vertices,
      DijkstraGraph.infinity in *; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_6 : dijkstra_linked_forward_star_decrease_key_entail_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof
    (forward_star_model_head_case_0
      g vertex_count0 edge_count
      head_values to_values
      weight_values next_values
      cur_vertex PreH5 PreH17 ltac:(lia)) as Hhead.
  assert (Hcur_valid : vertex_valid g cur_vertex)
    by (unfold vertex_valid, DijkstraGraph.vertex_valid;
        unfold graph_has_size in PreH5; lia).
  pose (visited_edge_cur := fun v : Z => visited_cur v \/ v = cur_vertex).
  assert (Hvisit_add : visited_set_add visited_cur cur_vertex visited_edge_cur)
    by (unfold visited_set_add, visited_edge_cur; tauto).
  pose proof
    (dijkstra_dk_map_after_pop_edge_loop_state
      g edge_count source
      head_values to_values
      weight_values next_values
      visited_cur visited_edge_cur dist_cur queue_map_2
      cur_vertex cur_distance X
      PreH17 Hcur_valid Hvisit_add PreH16)
    as Hedge_state.
  pose proof
    (dijkstra_dk_map_after_pop_refines_to_edge_loop
      g edge_count source
      head_values to_values
      weight_values next_values
      visited_cur visited_edge_cur dist_cur queue_map_2
      cur_vertex cur_distance X
      PreH17 Hcur_valid Hvisit_add PreH16)
    as Hedge_refines.
  destruct Hhead as [Hhead_nil | Hhead_edge].
  - Left.
    Exists visited_cur visited_edge_cur dist_cur queue_map_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_cur).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000 queue_map_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia.
  - Right.
    Exists visited_cur visited_edge_cur dist_cur queue_map_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_cur).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000 queue_map_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia.
      * unfold edge_index in Hhead_edge; lia.
      * unfold edge_index in Hhead_edge; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_7 : dijkstra_linked_forward_star_decrease_key_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (forward_star_model_edge_bounds
      g edge_count
      head_values to_values
      weight_values next_values
      edge PreH18 ltac:(unfold edge_index; lia))
    as (Hto_graph & Hto_storage & Hweight_bounds & _).
  assert (Hto_vertex_count :
    0 <= Znth edge to_values 0 < vertex_count0)
    by (unfold graph_has_size in PreH6; lia).
  Exists visited_cur visited_edge dist_edge queue_map_2.
  split_pure_spatial.
  - sepcon_assoc_change; cancel.
  - split_pures; dump_pre_spatial; auto; try reflexivity; try lia;
    try (unfold storage_index, DijkstraGraph.max_vertices in Hto_storage; lia);
    try (unfold DijkstraGraph.infinity in Hweight_bounds; lia).
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_8 : dijkstra_linked_forward_star_decrease_key_entail_wit_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (dk_store_heap_size_data_bound
    (( &( "queue_key" ) ) + (0 * sizeof(INT)))
    (( &( "queue_data" ) ) + (0 * sizeof(INT)))
    (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
    10 100000 queue_map_2 queue_size).
  Intros_p Hqueue_size_bounds.
  destruct Hqueue_size_bounds as
    (Hqueue_size_nonneg & Hqueue_size_data & Hqueue_size_capacity).
  assert (Hneighbor_valid : vertex_valid g neighbor).
  {
    unfold vertex_valid, DijkstraGraph.vertex_valid.
    unfold graph_has_size in PreH8; lia.
  }
  assert (Hneighbor_storage : storage_index neighbor)
    by (unfold storage_index, DijkstraGraph.max_vertices; lia).
  assert (Hdist_cell_neighbor :
    dist_cell dist_edge neighbor = Znth neighbor dist_edge 0).
  {
    apply dist_cell_Znth_0.
    - unfold dijkstra_dk_map_edge_loop_state in PreH25.
      destruct PreH25 as [Hloop _].
      unfold dijkstra_dk_map_loop_state in Hloop.
      tauto.
    - exact Hneighbor_storage.
  }
  assert (Hdist_neighbor_safe :
    0 <= dist_cell dist_edge neighbor <= DijkstraGraph.infinity).
  {
    unfold dijkstra_dk_map_edge_loop_state in PreH25.
    destruct PreH25 as [Hloop _].
    unfold dijkstra_dk_map_loop_state in Hloop.
    destruct Hloop as (_ & _ & _ & _ & Hsafe & _).
    apply Hsafe.
    exact Hneighbor_storage.
  }
  assert (Hrelax_cell :
    cur_distance + edge_weight0 < dist_cell dist_edge neighbor)
    by (rewrite Hdist_cell_neighbor; exact PreH1).
  assert (Hcandidate_bounds :
    0 <= cur_distance + edge_weight0 < DijkstraGraph.infinity)
    by (unfold DijkstraGraph.infinity in *; lia).
  assert (Hedge_state_after :
    dijkstra_dk_map_edge_loop_state g source visited_edge
      cur_vertex cur_distance edge
      (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge)
      queue_map_2).
  {
    eapply (dijkstra_dk_map_edge_loop_state_relax_update
      g vertex_count0 source visited_edge
      cur_vertex cur_distance edge neighbor edge_weight0
      (cur_distance + edge_weight0) dist_edge queue_map_2).
    - exact PreH8.
    - exact Hneighbor_valid.
    - exact Hneighbor_storage.
    - exact Hcandidate_bounds.
    - lia.
    - reflexivity.
    - exact Hrelax_cell.
    - exact PreH25.
  }
  assert (Hupdate_pre :
    partial_map_update_or_add_pre queue_map_2 neighbor
      (cur_distance + edge_weight0)).
  {
    pose proof PreH26 as Hrefines_parts.
    unfold dijkstra_dk_map_edge_loop_refines in Hrefines_parts.
    destruct Hrefines_parts as (_ & Hexact & _).
    destruct Hexact as (Hitem & _Hcover).
    destruct (classic (partial_map_absent queue_map_2 neighbor))
      as [Habs | Hnot_abs].
    - left; exact Habs.
    - right.
      unfold partial_map_decrease_key_pre, decrease_key_pre.
      unfold partial_map_absent, partial_map_get in Hnot_abs.
      destruct (queue_map_2 neighbor) as [old_key |] eqn:Hget.
      + exists old_key.
        split; [exact Hget |].
        specialize (Hitem neighbor old_key Hget)
          as (_ & _ & Hold_eq & _).
        lia.
      + contradiction Hnot_abs; reflexivity.
  }
  assert (Hafter_relax :
    dijkstra_dk_map_after_relax_refines g source
      cur_vertex cur_distance edge neighbor (cur_distance + edge_weight0)
      head_values to_values
      weight_values next_values
      visited_edge
      (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge)
      queue_map_2 X).
  {
    eapply dijkstra_dk_map_edge_loop_refines_relax_to_after_relax.
    - exact PreH8.
    - exact PreH27.
    - unfold edge_index; lia.
    - exact PreH25.
    - lia.
    - exact PreH17.
    - exact PreH18.
    - reflexivity.
    - exact Hneighbor_valid.
    - exact Hneighbor_storage.
    - exact Hcandidate_bounds.
    - lia.
    - unfold DijkstraGraph.infinity; lia.
    - exact Hrelax_cell.
    - exact PreH26.
  }
  pose proof Hupdate_pre as Hupdate_pre_keep.
  set (queue_map_after :=
    partial_map_update_or_add queue_map_2 neighbor
      (cur_distance + edge_weight0)).
  destruct Hupdate_pre as [Habsent | Hdecrease].
  - assert (Hupdate_result :
      dk_map_queue_update_or_push_result queue_map_2 queue_map_after
        queue_size (queue_size + 1) neighbor (cur_distance + edge_weight0)).
    {
      unfold dk_map_queue_update_or_push_result,
        partial_map_update_or_add_size, queue_map_after.
      split; [left; split; [exact Habsent | reflexivity] | reflexivity].
    }
    Exists visited_cur visited_edge (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge) queue_map_2 queue_map_after (queue_size + 1).
    split_pure_spatial.
    + cancel (IntArray.full dist 10
        (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge)).
      cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000 queue_map_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia;
        try exact PreH24; try exact Hedge_state_after;
        try exact Hafter_relax; try exact Hupdate_pre_keep;
        try exact Hupdate_result; try exact PreH27.
  - assert (Hupdate_result :
      dk_map_queue_update_or_push_result queue_map_2 queue_map_after
        queue_size queue_size neighbor (cur_distance + edge_weight0)).
    {
      unfold dk_map_queue_update_or_push_result,
        partial_map_update_or_add_size, queue_map_after.
      split; [right; split; [exact Hdecrease | reflexivity] | reflexivity].
    }
    Exists visited_cur visited_edge
      (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge)
      queue_map_2 queue_map_after queue_size.
    split_pure_spatial.
    + cancel (IntArray.full dist 10
        (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge)).
      cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000 queue_map_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia;
        try exact PreH24; try exact Hedge_state_after;
        try exact Hafter_relax; try exact Hupdate_pre_keep;
        try exact Hupdate_result; try exact PreH27.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_1 : dijkstra_linked_forward_star_decrease_key_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof
    (forward_star_model_next_case_0
      g edge_count head_values
      to_values weight_values
      next_values edge PreH31
      ltac:(unfold edge_index; lia)) as Hnext.
  assert (Hnext_nonneg : -1 <= Znth edge next_values 0)
    by (destruct Hnext as [Hnext_nil | Hnext_edge];
        [rewrite Hnext_nil | unfold edge_index in Hnext_edge]; lia).
  assert (Hn_after_bounds : 0 <= n_after /\ n_after <= 100000).
  {
    pose proof PreH1 as Hresult_size.
    destruct Hresult_size as [(_ & Hn_after) | (_ & Hn_after)];
      subst n_after; lia.
  }
  assert (Hcur_valid : vertex_valid g cur_vertex).
  {
    unfold vertex_valid, DijkstraGraph.vertex_valid.
    unfold graph_has_size in PreH7; lia.
  }
  assert (Hupdate_result_actual :
    dk_map_queue_update_or_push_result queue_map_before
      (partial_map_update_or_add queue_map_before neighbor candidate)
      queue_size n_after neighbor candidate).
  {
    unfold dk_map_queue_update_or_push_result.
    split; [exact PreH1 | reflexivity].
  }
  assert (Hrefines_next :
    dijkstra_dk_map_edge_loop_refines g source cur_vertex
      cur_distance (Znth edge next_values 0)
      head_values to_values
      weight_values next_values
      visited_edge dist_after
      (partial_map_update_or_add queue_map_before neighbor candidate)
      X).
  {
    eapply dijkstra_dk_map_after_relax_refines_update_to_edge_loop.
    - exact PreH31.
    - exact Hcur_valid.
    - unfold edge_index; lia.
    - exact PreH16.
    - exact Hupdate_result_actual.
    - exact PreH28.
  }
  assert (Hedge_next :
    dijkstra_dk_map_edge_loop_state g source visited_edge
      cur_vertex cur_distance (Znth edge next_values 0)
      dist_after
      (partial_map_update_or_add queue_map_before neighbor candidate)).
  {
    eapply dijkstra_dk_map_after_relax_update_edge_loop_state.
    - exact PreH31.
    - unfold edge_index; lia.
    - exact PreH27.
    - exact Hupdate_result_actual.
    - exact PreH28.
  }
  destruct Hnext as [Hnext_nil | Hnext_edge].
  - Left.
    Exists visited_cur visited_edge dist_after
      (partial_map_update_or_add queue_map_before neighbor candidate).
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_after).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000
        (partial_map_update_or_add queue_map_before neighbor candidate)
        n_after).
    + destruct Hn_after_bounds as (Hn_lower & Hn_upper).
      split_pures; dump_pre_spatial; auto; try lia;
        try exact PreH26; try exact Hedge_next;
        try exact Hrefines_next; try exact Hnext_nil.
  - Right.
    Exists visited_cur visited_edge dist_after
      (partial_map_update_or_add queue_map_before neighbor candidate).
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_after).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000
        (partial_map_update_or_add queue_map_before neighbor candidate)
        n_after).
    + destruct Hn_after_bounds as (Hn_lower & Hn_upper).
      split_pures; dump_pre_spatial; auto; try lia;
        try exact PreH26; try exact Hedge_next;
        try exact Hrefines_next.
      * unfold edge_index in Hnext_edge; lia.
      * unfold edge_index in Hnext_edge; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_2 : dijkstra_linked_forward_star_decrease_key_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof
    (forward_star_model_next_case_0
      g edge_count head_values
      to_values weight_values
      next_values edge PreH27
      ltac:(unfold edge_index; lia)) as Hnext.
  assert (Hnext_nonneg : -1 <= Znth edge next_values 0)
    by (destruct Hnext as [Hnext_nil | Hnext_edge];
        [rewrite Hnext_nil | unfold edge_index in Hnext_edge]; lia).
  assert (Hedge_next :
    dijkstra_dk_map_edge_loop_state g source visited_edge
      cur_vertex cur_distance (Znth edge next_values 0)
      dist_edge queue_map_2).
  {
    eapply dijkstra_dk_map_edge_loop_next_state; eauto.
  }
  assert (Hneighbor_valid : vertex_valid g neighbor).
  {
    unfold vertex_valid, DijkstraGraph.vertex_valid.
    unfold graph_has_size in PreH8; lia.
  }
  assert (Hdist_cell_neighbor :
    dist_cell dist_edge neighbor = Znth neighbor dist_edge 0).
  {
    apply (dist_cell_Znth_0 dist_edge neighbor).
    - unfold dijkstra_dk_map_edge_loop_state in PreH25.
      destruct PreH25 as [Hloop _].
      unfold dijkstra_dk_map_loop_state in Hloop.
      tauto.
    - unfold storage_index, DijkstraGraph.max_vertices; lia.
  }
  assert (Hrefines_next :
    dijkstra_dk_map_edge_loop_refines g source cur_vertex
      cur_distance (Znth edge next_values 0)
      head_values to_values
      weight_values next_values
      visited_edge dist_edge queue_map_2 X).
  {
    eapply dijkstra_dk_map_edge_loop_refines_no_relax_to_next.
    - exact PreH27.
    - unfold edge_index; lia.
    - exact PreH25.
    - lia.
    - exact PreH17.
    - exact PreH18.
    - exact Hneighbor_valid.
    - right; right.
      rewrite Hdist_cell_neighbor.
      exact PreH1.
    - exact PreH26.
  }
  destruct Hnext as [Hnext_nil | Hnext_edge].
  - Left.
    Exists visited_cur visited_edge dist_edge queue_map_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_edge).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000 queue_map_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia;
        try exact Hedge_next; try exact Hrefines_next; try exact Hnext_nil.
  - Right.
    Exists visited_cur visited_edge dist_edge queue_map_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_edge).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000 queue_map_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia;
        try exact Hedge_next; try exact Hrefines_next.
      * unfold edge_index in Hnext_edge; lia.
      * unfold edge_index in Hnext_edge; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_3 : dijkstra_linked_forward_star_decrease_key_entail_wit_9_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof
    (forward_star_model_next_case_0
      g edge_count head_values
      to_values weight_values
      next_values edge PreH26
      ltac:(unfold edge_index; lia)) as Hnext.
  assert (Hnext_nonneg : -1 <= Znth edge next_values 0)
    by (destruct Hnext as [Hnext_nil | Hnext_edge];
        [rewrite Hnext_nil | unfold edge_index in Hnext_edge]; lia).
  assert (Hedge_next :
    dijkstra_dk_map_edge_loop_state g source visited_edge
      cur_vertex cur_distance (Znth edge next_values 0)
      dist_edge queue_map_2).
  {
    eapply dijkstra_dk_map_edge_loop_next_state; eauto.
  }
  assert (Hneighbor_valid : vertex_valid g neighbor).
  {
    unfold vertex_valid, DijkstraGraph.vertex_valid.
    unfold graph_has_size in PreH7; lia.
  }
  assert (Hrefines_next :
    dijkstra_dk_map_edge_loop_refines g source cur_vertex
      cur_distance (Znth edge next_values 0)
      head_values to_values
      weight_values next_values
      visited_edge dist_edge queue_map_2 X).
  {
    eapply dijkstra_dk_map_edge_loop_refines_no_relax_to_next.
    - exact PreH26.
    - unfold edge_index; lia.
    - exact PreH24.
    - lia.
    - exact PreH16.
    - exact PreH17.
    - exact Hneighbor_valid.
    - right; left; exact PreH1.
    - exact PreH25.
  }
  destruct Hnext as [Hnext_nil | Hnext_edge].
  - Left.
    Exists visited_cur visited_edge dist_edge queue_map_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_edge).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000 queue_map_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia.
  - Right.
    Exists visited_cur visited_edge dist_edge queue_map_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_edge).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
        10 100000 queue_map_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia.
      * unfold edge_index in Hnext_edge; lia.
      * unfold edge_index in Hnext_edge; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_10 : dijkstra_linked_forward_star_decrease_key_entail_wit_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hloop_state :
    dijkstra_dk_map_loop_state g source
      visited_edge dist_edge queue_map_2).
  {
    eapply dijkstra_dk_map_edge_loop_to_loop_state; eauto.
  }
  assert (Hrefines_loop :
    dijkstra_dk_map_loop_refines g source
      head_values to_values
      weight_values next_values
      visited_edge dist_edge queue_map_2 X).
  {
    eapply dijkstra_dk_map_edge_loop_refines_break_to_loop; eauto.
  }
  Exists visited_edge dist_edge queue_map_2.
  split_pure_spatial.
  - cancel (IntArray.full head vertex_count0 head_values).
    cancel (IntArray.full to edge_count to_values).
    cancel (IntArray.full weight edge_count weight_values).
    cancel (IntArray.full next edge_count next_values).
    cancel (IntArray.full dist 10 dist_edge).
    cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT)))
      10 100000 queue_map_2 queue_size).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_11 : dijkstra_linked_forward_star_decrease_key_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst queue_size.
  replace (&("queue_key") + 0 * sizeof(INT)) with (&("queue_key")) by lia.
  replace (&("queue_data") + 0 * sizeof(INT)) with (&("queue_data")) by lia.
  replace (&("queue_pos") + 0 * sizeof(INT)) with (&("queue_pos")) by lia.
  rewrite dijkstra_dk_store_heap_zero_to_undef_fulls.
  Intros_p Hempty.
  assert (Hreturn :
    safeExec (graph_state_model g visited_cur dist_cur)
      (return tt) X).
  {
    eapply dijkstra_dk_map_loop_refines_empty_to_return; eauto.
  }
  Exists visited_cur dist_cur queue_map.
  split_pure_spatial.
  + sepcon_assoc_change; repeat cancel.
  + split_pures; dump_pre_spatial; auto.
Qed.
