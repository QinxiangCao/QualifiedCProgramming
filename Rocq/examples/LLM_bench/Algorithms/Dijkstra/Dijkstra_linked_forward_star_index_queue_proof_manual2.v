From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.Dijkstra Require Import Dijkstra_linked_forward_star_index_queue_goal.
From SimpleC.EE.LLM_bench.Algorithms.Dijkstra Require Import Dijkstra_linked_forward_star_index_queue_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.StateRelMonad Require Export StateRelMonad.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.
Require Import Algorithms.Dijkstra.Dijkstra.
From GraphLib Require Import Zweight.
Require Import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_lib.
Import DijkstraGraph.
Import DijkstraLinkedForwardStar.
Import DijkstraIndexQueue.
Local Open Scope sac.

Require Import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_proof_manual1.

#[local] Existing Instance Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_1 : dijkstra_linked_forward_star_index_queue_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (fun _ : Z => False) dist1
    (list_to_multiset (@nil (Z * Z)))
    (multiset_insert (list_to_multiset (@nil (Z * Z))) (heap_item 0 source)).
  split_pure_spatial.
  - cancel (IntArray.full head vertex_count0 head_values).
    cancel (IntArray.full to edge_count to_values).
    cancel (IntArray.full weight edge_count weight_values).
    cancel (IntArray.full next edge_count next_values).
    cancel (IntArray.full dist 10 dist1).
    unfold store_heap.
    Exists (@nil Z) (@nil Z).
    rewrite !IntArray.full_empty.
    split_pure_spatial.
    + repeat rewrite sepcon_emp_equiv.
      Intros.
      change 100000 with heap_capacity.
      replace (&("queue_key") + 0 * sizeof(INT)) with (&("queue_key")) by lia.
      replace (&("queue_data") + 0 * sizeof(INT)) with (&("queue_data")) by lia.
      pose proof (undef_seg_to_heap_tail (&("queue_key")) 0 ltac:(unfold heap_capacity; lia)) as Hkey.
      pose proof (undef_seg_to_heap_tail (&("queue_data")) 0 ltac:(unfold heap_capacity; lia)) as Hdata.
      remember heap_capacity as capacity eqn:Hcapacity in *.
      sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("queue_key")) capacity).
      sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("queue_data")) capacity).
      sep_apply_l_atomic Hkey.
      sep_apply_l_atomic Hdata.
      cancel.
    + split_pures; dump_pre_spatial.
      unfold heap_representation, heap_relation, heap_ordered,
        multiset_size, list_to_multiset, pair_list.
      simpl; repeat split; try lia; try constructor.
      all: try (intros child Hchild; lia).
      all: try lia.
  - split_pures; dump_pre_spatial; auto; try lia.
    + unfold visited_set_empty; tauto.
    + unfold index_queue_push_result; reflexivity.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_2 : dijkstra_linked_forward_star_index_queue_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst queue_size.
  replace (0 + 1) with 1 in * by lia.
  pose proof PreH8 as Hinit_dist.
  unfold index_queue_push_result in PreH12.
  subst queue_set_initial_after.
  Exists visited_init dist_init
    (multiset_insert (list_to_multiset (@nil (Z * Z)))
      (heap_item 0 source)).
  split_pure_spatial.
  - cancel (IntArray.full head vertex_count0 head_values).
    cancel (IntArray.full to edge_count to_values).
    cancel (IntArray.full weight edge_count weight_values).
    cancel (IntArray.full next edge_count next_values).
    cancel (IntArray.full dist 10 dist_init).
    subst queue_set_empty.
    cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT)))
      (multiset_insert (list_to_multiset (@nil (Z * Z)))
        (heap_item 0 source)) 1).
  - split_pures; dump_pre_spatial; auto; try lia.
    + unfold dijkstra_heap_loop_state.
      destruct PreH8 as (Hdist_shape & Hdist_safe & _).
      split; [eapply forward_star_model_graph_wf; eauto |].
      split; [exact PreH3 |].
      split; [exact PreH4 |].
      split; [exact Hdist_shape |].
      split; [exact Hdist_safe |].
      unfold heap_queue_items_valid, list_to_multiset, multiset_insert,
          heap_item, item_data, item_key.
      simpl.
      intros item [Hitem | []]; subst item; simpl.
      split; [exact PreH3 | unfold DijkstraGraph.infinity; lia].
    + eapply dijkstra_heap_lfs_initial_to_loop_refines.
      * exact PreH2.
      * exact PreH10.
      * exact Hinit_dist.
      * unfold index_queue_push_result; reflexivity.
      * exact PreH9.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_3 : dijkstra_linked_forward_star_index_queue_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct popped as [pop_key pop_data].
  simpl in *.
  subst key_out_v data_out_v.
  assert (Hpop :
    index_queue_pop_result queue_set
      (multiset_remove queue_set (pop_key, pop_data))
      pop_data pop_key).
  {
    unfold index_queue_pop_result.
    exists (pop_key, pop_data).
    split; [unfold heap_item; reflexivity |].
    split; [exact PreH3 | reflexivity].
  }
  pose proof
    (dijkstra_heap_pop_result_bounds
      g vertex_count0 source visited_cur
      dist_cur queue_set
      (multiset_remove queue_set (pop_key, pop_data))
      pop_data pop_key PreH9 PreH12 Hpop)
    as (Hpop_storage & Hpop_vertex_bounds & Hpop_distance_bounds).
  pose proof
    (dijkstra_heap_loop_refines_pop
      g source
      head_values to_values
      weight_values next_values
      visited_cur dist_cur queue_set
      (multiset_remove queue_set (pop_key, pop_data))
      pop_data pop_key X Hpop PreH12 PreH13)
    as Hafter_pop.
  Exists visited_cur dist_cur queue_set (multiset_remove queue_set (pop_key, pop_data)).
  split_pure_spatial.
  - cancel (IntArray.full head vertex_count0 head_values).
    cancel (IntArray.full to edge_count to_values).
    cancel (IntArray.full weight edge_count weight_values).
    cancel (IntArray.full next edge_count next_values).
    cancel (IntArray.full dist 10 dist_cur).
    cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT)))
      (multiset_remove queue_set (pop_key, pop_data))
      (queue_size - 1)).
  - split_pures; dump_pre_spatial; auto; try lia.
    + unfold storage_index, DijkstraGraph.max_vertices in *; lia.
    + unfold DijkstraGraph.infinity in *; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_4 : dijkstra_linked_forward_star_index_queue_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof
    (forward_star_model_head_case_0
      g vertex_count0 edge_count
      head_values to_values
      weight_values next_values
      cur_vertex PreH6 PreH18 ltac:(lia)) as Hhead.
  assert (Hcur_valid : vertex_valid g cur_vertex)
    by (unfold vertex_valid, DijkstraGraph.vertex_valid;
        unfold graph_has_size in PreH6; lia).
  assert (Hdist : dist_cell dist_cur cur_vertex = cur_distance).
  {
    rewrite PreH1.
    apply dist_cell_Znth_0; [unfold dijkstra_heap_loop_state in PreH9; tauto |].
    exact PreH10.
  }
  assert (Hedge_nonneg : -1 <= Znth cur_vertex head_values 0)
    by (destruct Hhead as [Hhead_nil | Hhead_edge];
        [rewrite Hhead_nil | unfold edge_index in Hhead_edge]; lia).
  pose (visited_edge_cur := fun v : Z => visited_cur v \/ v = cur_vertex).
  assert (Hvisit_add : visited_set_add visited_cur cur_vertex visited_edge_cur)
    by (unfold visited_set_add, visited_edge_cur; tauto).
  pose proof
    (dijkstra_heap_loop_state_pop
      g source visited_cur dist_cur
      queue_set_before queue_set_2 cur_vertex cur_distance PreH9 PreH16)
    as Hloop_after_pop.
  assert (Hedge_state :
    dijkstra_heap_edge_loop_state g source
      visited_edge_cur cur_vertex cur_distance
      (Znth cur_vertex head_values 0) dist_cur queue_set_2).
  {
    unfold dijkstra_heap_edge_loop_state.
    split; [exact Hloop_after_pop |].
    split; [exact Hcur_valid |].
    split; [exact Hdist | exact Hedge_nonneg].
  }
  assert (Hedge_refines :
    dijkstra_heap_edge_loop_refines g source cur_vertex
      cur_distance (Znth cur_vertex head_values 0)
      head_values to_values
      weight_values next_values
      visited_edge_cur dist_cur queue_set_2 X).
  {
    eapply dijkstra_heap_after_pop_refines_equal_to_edge_loop; eauto.
    eapply forward_star_head_0_nil_or_chain; eauto.
  }
  destruct Hhead as [Hhead_nil | Hhead_edge].
  - Left.
    Exists visited_cur visited_edge_cur dist_cur queue_set_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_cur).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia.
  - Right.
    Exists visited_cur visited_edge_cur dist_cur queue_set_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_cur).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia.
      * unfold edge_index in Hhead_edge; lia.
      * unfold edge_index in Hhead_edge; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_5 : dijkstra_linked_forward_star_index_queue_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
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
  Exists visited_cur visited_edge dist_edge queue_set_2.
  split_pure_spatial.
  - cancel (IntArray.full head vertex_count0 head_values).
    cancel (IntArray.full to edge_count to_values).
    cancel (IntArray.full weight edge_count weight_values).
    cancel (IntArray.full next edge_count next_values).
    cancel (IntArray.full dist 10 dist_edge).
    cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
  - split_pures; dump_pre_spatial; auto; try reflexivity; try lia;
    try (unfold storage_index, DijkstraGraph.max_vertices in Hto_storage; lia);
    try (unfold DijkstraGraph.infinity in Hweight_bounds; lia).
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_6 : dijkstra_linked_forward_star_index_queue_entail_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (store_heap_size_eq (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT)))
    queue_set_2 queue_size).
  Intros_p Hqueue_size_eq.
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
    - unfold dijkstra_heap_edge_loop_state in PreH25.
      destruct PreH25 as [Hloop _].
      unfold dijkstra_heap_loop_state in Hloop.
      tauto.
    - exact Hneighbor_storage.
  }
  assert (Hdist_neighbor_safe :
    0 <= dist_cell dist_edge neighbor <= DijkstraGraph.infinity).
  {
    unfold dijkstra_heap_edge_loop_state in PreH25.
    destruct PreH25 as [Hloop _].
    unfold dijkstra_heap_loop_state in Hloop.
    destruct Hloop as (_ & _ & _ & _ & Hsafe & _).
    apply Hsafe.
    exact Hneighbor_storage.
  }
  assert (Hcandidate_bounds :
    0 <= cur_distance + edge_weight0 < DijkstraGraph.infinity)
    by (rewrite <- Hdist_cell_neighbor in PreH1; lia).
  assert (Hrelax_cell :
    cur_distance + edge_weight0 < dist_cell dist_edge neighbor)
    by (rewrite Hdist_cell_neighbor; exact PreH1).
  assert (Hedge_state_after :
    dijkstra_heap_edge_loop_state g source visited_edge
      cur_vertex cur_distance edge
      (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge)
      queue_set_2).
	  {
	    eapply (dijkstra_heap_edge_loop_state_relax_update
	      g vertex_count0 source visited_edge
	      cur_vertex cur_distance edge neighbor edge_weight0
	      (cur_distance + edge_weight0) dist_edge queue_set_2).
	    - exact PreH8.
	    - exact Hneighbor_valid.
	    - exact Hneighbor_storage.
	    - exact Hcandidate_bounds.
	    - lia.
	    - reflexivity.
	    - exact Hrelax_cell.
	    - exact PreH25.
	  }
  assert (Hafter_relax :
    dijkstra_heap_after_relax_refines g source
      cur_vertex cur_distance edge neighbor (cur_distance + edge_weight0)
      head_values to_values
      weight_values next_values
      visited_edge
      (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge)
      queue_set_2 X).
  {
    eapply dijkstra_heap_edge_loop_refines_relax_to_after_relax.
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
  assert (Hpush :
    index_queue_push_result queue_set_2
      (multiset_insert queue_set_2
        (heap_item (cur_distance + edge_weight0) neighbor))
      neighbor (cur_distance + edge_weight0))
    by (unfold index_queue_push_result; reflexivity).
  assert (Hqueue_room : queue_size < 100000).
  {
    pose proof PreH26 as Hrefines_for_cap.
    unfold dijkstra_heap_edge_loop_refines in Hrefines_for_cap.
    destruct Hrefines_for_cap as (_ & Hcap & _).
    assert (Hwf : DijkstraGraph.graph_wf g)
      by (unfold dijkstra_heap_edge_loop_state,
            dijkstra_heap_loop_state in PreH25; tauto).
    assert (Hcur_valid : vertex_valid g cur_vertex)
      by (unfold dijkstra_heap_edge_loop_state in PreH25; tauto).
    pose proof
      (forward_star_model_edge_safe _ _ _ _ _ _ PreH27)
      as (_ & _ & Hnext_len & _).
    assert (Hedge_next_bound :
      0 <= edge < Zlength next_values)
      by (rewrite Hnext_len; lia).
    pose proof
      (heap_queue_edge_capacity_state_has_push_room
        g visited_edge cur_vertex edge
        head_values to_values
        next_values queue_set_2 neighbor
        Hwf Hcur_valid Hneighbor_valid PreH17 Hedge_next_bound Hcap)
	      as Hroom.
    rewrite Hqueue_size_eq in Hroom.
    unfold DijkstraGraph.max_vertices in Hroom.
    lia.
  }
  Exists visited_cur visited_edge (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge) queue_set_2 (multiset_insert queue_set_2
          (heap_item (cur_distance + edge_weight0) neighbor)).
  split_pure_spatial.
  - cancel (IntArray.full dist 10
      (replace_Znth neighbor (cur_distance + edge_weight0) dist_edge)).
    cancel (IntArray.full head vertex_count0 head_values).
    cancel (IntArray.full to edge_count to_values).
    cancel (IntArray.full weight edge_count weight_values).
    cancel (IntArray.full next edge_count next_values).
    cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
  - split_pures; dump_pre_spatial; auto; try lia;
      try exact PreH24; try exact Hedge_state_after;
      try exact Hafter_relax; try exact Hpush; try exact PreH27.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_7_1 : dijkstra_linked_forward_star_index_queue_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold index_queue_push_result in PreH28.
  subst queue_set_after.
  assert (Hneighbor_valid : vertex_valid g neighbor).
  {
    unfold vertex_valid, DijkstraGraph.vertex_valid.
    unfold graph_has_size in PreH6; lia.
  }
  pose proof
    (dijkstra_heap_edge_loop_to_loop_state
      g source visited_edge cur_vertex cur_distance edge
      dist_after queue_set_before PreH26) as Hloop_before.
  assert (Hcandidate_bounds :
    0 <= candidate <= DijkstraGraph.infinity)
    by (unfold DijkstraGraph.infinity; lia).
  assert (Hloop_push :
    dijkstra_heap_loop_state g source
      visited_edge dist_after
      (multiset_insert queue_set_before (heap_item candidate neighbor))).
  {
    eapply dijkstra_heap_loop_state_push; eauto.
    unfold index_queue_push_result; reflexivity.
  }
  unfold dijkstra_heap_edge_loop_state in PreH26.
  destruct PreH26 as (_ & Hcur_valid & Hdist & Hedge_nonneg_old).
  assert (Hedge_push :
    dijkstra_heap_edge_loop_state g source
      visited_edge cur_vertex cur_distance edge dist_after
      (multiset_insert queue_set_before (heap_item candidate neighbor))).
  {
    unfold dijkstra_heap_edge_loop_state.
    split; [exact Hloop_push |].
    split; [exact Hcur_valid |].
    split; [exact Hdist | exact Hedge_nonneg_old].
  }
  pose proof
    (forward_star_model_next_case_0
      g edge_count head_values
      to_values weight_values
      next_values edge PreH29
      ltac:(unfold edge_index; lia)) as Hnext.
  assert (Hnext_nonneg : -1 <= Znth edge next_values 0)
    by (destruct Hnext as [Hnext_nil | Hnext_edge];
        [rewrite Hnext_nil | unfold edge_index in Hnext_edge]; lia).
  assert (Hedge_next :
    dijkstra_heap_edge_loop_state g source
      visited_edge cur_vertex cur_distance
      (Znth edge next_values 0) dist_after
      (multiset_insert queue_set_before (heap_item candidate neighbor))).
  {
    apply (dijkstra_heap_edge_loop_next
      g source visited_edge cur_vertex cur_distance edge);
      auto.
  }
  assert (Hrefines_next :
    dijkstra_heap_edge_loop_refines g source cur_vertex
      cur_distance (Znth edge next_values 0)
      head_values to_values
      weight_values next_values
      visited_edge dist_after
      (multiset_insert queue_set_before (heap_item candidate neighbor))
      X).
  {
    eapply dijkstra_heap_after_relax_refines_push_to_edge_loop.
    - exact PreH29.
    - exact Hcur_valid.
    - unfold edge_index; lia.
    - exact PreH15.
    - unfold index_queue_push_result; reflexivity.
    - exact PreH27.
  }
  destruct Hnext as [Hnext_nil | Hnext_edge].
  - Left.
    Exists visited_cur visited_edge dist_after
      (multiset_insert queue_set_before (heap_item candidate neighbor)).
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_after).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT)))
        (multiset_insert queue_set_before (heap_item candidate neighbor))
        (queue_size + 1)).
    + split_pures; dump_pre_spatial; auto; try lia;
        try (unfold heap_capacity; lia);
        try exact Hedge_next; try exact Hrefines_next; try exact Hnext_nil.
  - Right.
    Exists visited_cur visited_edge dist_after
      (multiset_insert queue_set_before (heap_item candidate neighbor)).
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_after).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT)))
        (multiset_insert queue_set_before (heap_item candidate neighbor))
        (queue_size + 1)).
    + split_pures; dump_pre_spatial; auto; try lia;
        try (unfold heap_capacity; lia);
        try exact Hedge_next; try exact Hrefines_next.
      * unfold edge_index in Hnext_edge; lia.
      * unfold edge_index in Hnext_edge; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_7_2 : dijkstra_linked_forward_star_index_queue_entail_wit_7_2.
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
    dijkstra_heap_edge_loop_state g source visited_edge
      cur_vertex cur_distance (Znth edge next_values 0)
      dist_edge queue_set_2).
  {
    apply (dijkstra_heap_edge_loop_next
      g source visited_edge cur_vertex cur_distance edge);
      auto.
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
    - unfold dijkstra_heap_edge_loop_state in PreH25.
      destruct PreH25 as [Hloop _].
      unfold dijkstra_heap_loop_state in Hloop.
      tauto.
    - unfold storage_index, DijkstraGraph.max_vertices; lia.
  }
  assert (Hrefines_next :
    dijkstra_heap_edge_loop_refines g source cur_vertex
      cur_distance (Znth edge next_values 0)
      head_values to_values
      weight_values next_values
      visited_edge dist_edge queue_set_2 X).
  {
	    eapply dijkstra_heap_edge_loop_refines_no_relax_to_next.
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
    Exists visited_cur visited_edge dist_edge queue_set_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_edge).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia;
        try exact Hedge_next; try exact Hrefines_next; try exact Hnext_nil.
  - Right.
    Exists visited_cur visited_edge dist_edge queue_set_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_edge).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia;
        try exact Hedge_next; try exact Hrefines_next.
      * unfold edge_index in Hnext_edge; lia.
      * unfold edge_index in Hnext_edge; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_7_3 : dijkstra_linked_forward_star_index_queue_entail_wit_7_3.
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
    dijkstra_heap_edge_loop_state g source visited_edge
      cur_vertex cur_distance (Znth edge next_values 0)
      dist_edge queue_set_2).
  {
    apply (dijkstra_heap_edge_loop_next
      g source visited_edge cur_vertex cur_distance edge);
      auto.
  }
  assert (Hneighbor_valid : vertex_valid g neighbor).
  {
    unfold vertex_valid, DijkstraGraph.vertex_valid.
    unfold graph_has_size in PreH7; lia.
  }
  assert (Hrefines_next :
    dijkstra_heap_edge_loop_refines g source cur_vertex
      cur_distance (Znth edge next_values 0)
      head_values to_values
      weight_values next_values
      visited_edge dist_edge queue_set_2 X).
  {
	    eapply dijkstra_heap_edge_loop_refines_no_relax_to_next.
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
    Exists visited_cur visited_edge dist_edge queue_set_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_edge).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia.
  - Right.
    Exists visited_cur visited_edge dist_edge queue_set_2.
    split_pure_spatial.
    + cancel (IntArray.full head vertex_count0 head_values).
      cancel (IntArray.full to edge_count to_values).
      cancel (IntArray.full weight edge_count weight_values).
      cancel (IntArray.full next edge_count next_values).
      cancel (IntArray.full dist 10 dist_edge).
      cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
    + split_pures; dump_pre_spatial; auto; try lia.
      * unfold edge_index in Hnext_edge; lia.
      * unfold edge_index in Hnext_edge; lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_8_1 : dijkstra_linked_forward_star_index_queue_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hloop_state :
    dijkstra_heap_loop_state g source
      visited_edge dist_edge queue_set_2).
  {
    apply (dijkstra_heap_edge_loop_to_loop_state
      g source visited_edge cur_vertex cur_distance edge);
      auto.
  }
  assert (Hrefines_loop :
    dijkstra_heap_loop_refines g source
      head_values to_values
      weight_values next_values
      visited_edge dist_edge queue_set_2 X).
  {
    eapply dijkstra_heap_edge_loop_refines_break_to_loop; eauto.
  }
  Exists visited_edge dist_edge queue_set_2.
  split_pure_spatial.
  - cancel (IntArray.full head vertex_count0 head_values).
    cancel (IntArray.full to edge_count to_values).
    cancel (IntArray.full weight edge_count weight_values).
    cancel (IntArray.full next edge_count next_values).
    cancel (IntArray.full dist 10 dist_edge).
    cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_8_2 : dijkstra_linked_forward_star_index_queue_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hcur_valid : vertex_valid g cur_vertex).
  {
    unfold vertex_valid, DijkstraGraph.vertex_valid.
    unfold graph_has_size in PreH6; lia.
  }
  assert (Hdist_cell_cur :
    dist_cell dist_cur cur_vertex = Znth cur_vertex dist_cur 0).
  {
    apply (dist_cell_Znth_0 dist_cur cur_vertex).
    - unfold dijkstra_heap_loop_state in PreH9.
      tauto.
    - exact PreH10.
  }
  assert (Hdist_neq :
    cur_distance <> dist_cell dist_cur cur_vertex).
  {
    rewrite Hdist_cell_cur.
    exact PreH1.
  }
  pose proof
    (dijkstra_heap_loop_state_pop
      g source visited_cur dist_cur
      queue_set_before queue_set_2 cur_vertex cur_distance PreH9 PreH16)
    as Hloop_after_pop.
  assert (Hrefines_loop :
    dijkstra_heap_loop_refines g source
      head_values to_values
      weight_values next_values
      visited_cur dist_cur queue_set_2 X).
  {
    eapply dijkstra_heap_after_pop_refines_not_equal_to_loop; eauto.
  }
  Exists visited_cur dist_cur queue_set_2.
  split_pure_spatial.
  - cancel (IntArray.full head vertex_count0 head_values).
    cancel (IntArray.full to edge_count to_values).
    cancel (IntArray.full weight edge_count weight_values).
    cancel (IntArray.full next edge_count next_values).
    cancel (IntArray.full dist 10 dist_cur).
    cancel (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) queue_set_2 queue_size).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_9 : dijkstra_linked_forward_star_index_queue_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst queue_size.
  sep_apply_l_atomic (dijkstra_index_queue_store_heap_zero_to_emp
    (( &( "queue_key" ) ) + (0 * sizeof(INT)))
    (( &( "queue_data" ) ) + (0 * sizeof(INT)))
    queue_set).
  Intros.
  assert (Hsafe_return :
    safeExec (graph_state_model g visited_cur dist_cur)
      (return tt) X).
  {
    eapply dijkstra_heap_loop_refines_empty_to_return; eauto.
  }
  Exists visited_cur dist_cur queue_set.
  split_pure_spatial.
  - sepcon_assoc_change; repeat cancel.
    apply (dijkstra_index_queue_zero_segs_to_undef_full_pair
      ( &( "queue_key" ) ) ( &( "queue_data" ) ) 100000).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.
