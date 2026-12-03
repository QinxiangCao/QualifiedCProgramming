import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_proof_auto

import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_correctness

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_proof_manual


open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open DijkstraLinkedForwardStar DijkstraIndexQueue MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
attribute [local irreducible] heap_tail heap_spare
set_option maxRecDepth 4000
set_option maxHeartbeats 300000
-- Keep fixed-capacity queue arrays atomic; use explicit array lemmas below.
attribute [local irreducible] SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg

theorem proof_of_dijkstra_linked_forward_star_init_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_init_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_init_entail_wit_1
  right
  intro dist0 vertex_count source PreH1 PreH2 PreH3 PreH4 PreH5
  change TT && emp 
|--
  “ (dist_init_loop (0 : Int) dist0) ”
  &&  emp
  have hh := dist_init_loop_start PreH5
  entailer!

theorem proof_of_dijkstra_linked_forward_star_init_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_init_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_init_entail_wit_2
  right
  intro vertex_count source dist_cur i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  change TT && emp 
|--
  “ (dist_init_loop (i + 1) ((@replace_Znth Int) (i) (1000000000) (dist_cur))) ”
  &&  emp
  have hh := dist_init_loop_step PreH1 PreH8
  entailer!

theorem proof_of_dijkstra_linked_forward_star_init_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_init_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_init_return_wit_1
  right
  intro vertex_count source dist_cur i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  change TT && emp 
|--
  “ (dijkstra_init_dist vertex_count source ((@replace_Znth Int) (source) ((0 : Int)) (dist_cur))) ”
  &&  emp
  have hi : i=10 := by omega
  subst i
  have hh := dist_init_loop_to_dijkstra_init_dist ⟨PreH2,PreH3⟩ ⟨PreH4,PreH5⟩ PreH8
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_1
  right
  intro g head_values to_values weight_values next_values dist0 X vertex_count source edge_count dist1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  change (naive_C_Rules.IntArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_key" ) ) 100000)
|--
  EX visited_init : (Int -> Prop), EX queue_set_initial_after : (multiset (Int × Int)),
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_init_dist vertex_count source dist1) ” &&
  “ (dijkstra_heap_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (visited_set_empty visited_init) ” &&
  “ (index_queue_push_result ((@list_to_multiset (Int × Int)) ((@List.nil (Int × Int)))) queue_set_initial_after source (0 : Int)) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) ((@list_to_multiset (Int × Int)) ((@List.nil (Int × Int)))) (0 : Int))
  simp only [Int.zero_mul,Int.add_zero]
  have he : visited_set_empty (fun _ : Int=>False) := fun _=>id
  have hp : index_queue_push_result (list_to_multiset []) (singleton_source_queue source) source 0 := rfl
  Exists (fun _ : Int=>False) (singleton_source_queue source)
  have hh : heap_representation (list_to_multiset []) [] [] 0 := by
    refine ⟨by decide,by decide,rfl,rfl,rfl,List.Perm.refl _,?_⟩
    intro c hc;omega
  unfold store_heap
  Exists ([] : List Int) ([] : List Int)
  entailer_pure
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("queue_key")) 100000)
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("queue_data")) 100000)
  have hk : naive_C_Rules.IntArray.undef_seg (&("queue_key")) 0 100000 |-- heap_tail (&("queue_key")) 0 :=
    undef_seg_to_heap_tail _ _ ⟨by decide,by decide⟩
  have hd : naive_C_Rules.IntArray.undef_seg (&("queue_data")) 0 100000 |-- heap_tail (&("queue_data")) 0 :=
    undef_seg_to_heap_tail _ _ ⟨by decide,by decide⟩
  sep_apply hk
  sep_apply hd
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_2
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_set_empty visited_init dist_init queue_set_initial_after queue_size PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change TT && emp 
|--
  EX visited_cur : (Int -> Prop), EX queue_set : (multiset (Int × Int)),
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= 100000) ” &&
  “ (dijkstra_heap_loop_state g source visited_cur dist_init ((@multiset_insert (Int × Int)) (((@list_to_multiset (Int × Int)) ((@List.nil (Int × Int))))) ((heap_item ((0 : Int)) (source))))) ” &&
  “ (dijkstra_heap_loop_refines g source head_values to_values weight_values next_values visited_cur dist_init ((@multiset_insert (Int × Int)) (((@list_to_multiset (Int × Int)) ((@List.nil (Int × Int))))) ((heap_item ((0 : Int)) (source)))) X) ”
  &&  emp
  have hl := heap_initial_loop_state PreH2 PreH13.1 PreH3 PreH4 PreH10 PreH8
  have hr := heap_initial_to_loop_refines PreH2 PreH3 PreH10 PreH8 PreH9
  Exists visited_init (singleton_source_queue source)
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_3
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_set_empty queue_set visited_cur dist_cur queue_size popped key_out_v data_out_v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX queue_set_before : (multiset (Int × Int)), EX queue_set_2 : (multiset (Int × Int)),
  “ ((0 : Int) <= (queue_size - 1)) ” &&
  “ ((queue_size - 1) < 100000) ” &&
  “ (dijkstra_heap_loop_state g source visited_cur_2 dist_cur queue_set_before) ” &&
  “ (storage_index (item_data (popped))) ” &&
  “ ((0 : Int) <= (item_data (popped))) ” &&
  “ ((item_data (popped)) < vertex_count) ” &&
  “ ((item_data (popped)) < 10) ” &&
  “ ((0 : Int) <= (item_key (popped))) ” &&
  “ ((item_key (popped)) <= 1000000000) ” &&
  “ (index_queue_pop_result queue_set_before ((@multiset_remove (Int × Int)) (queue_set) (popped)) (item_data (popped)) (item_key (popped))) ” &&
  “ (dijkstra_heap_after_pop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_cur ((@multiset_remove (Int × Int)) (queue_set) (popped)) (item_data (popped)) (item_key (popped)) X) ”
  &&  emp
  have hp : index_queue_pop_result queue_set (multiset_remove queue_set popped) (item_data popped) (item_key popped) := ⟨popped,(by cases popped;rfl),PreH3,rfl⟩
  have hb := PreH12.2.2.2.2.2 popped PreH3.1
  have hu := graph_has_size_vertex_valid_bounds PreH9 hb.1
  have hs := graph_has_size_vertex_valid_storage PreH9 hb.1
  have h10 : item_data popped < 10 := hs.2
  have hr := heap_loop_refines_pop PreH12 hp PreH13
  Exists visited_cur queue_set (multiset_remove queue_set popped)
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_4
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_set_empty queue_set visited_cur dist_cur queue_set_before queue_set_2 queue_size cur_vertex cur_distance PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_cur)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_2 queue_size)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge : (Int -> Prop), EX dist_edge : (List Int), EX queue_set_3 : (multiset (Int × Int)),
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) dist_edge queue_set_3) ” &&
  “ ((Znth cur_vertex head_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_heap_edge_loop_refines g source cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) head_values to_values weight_values next_values visited_edge dist_edge queue_set_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_3 queue_size))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge : (Int -> Prop), EX dist_edge : (List Int), EX queue_set_3 : (multiset (Int × Int)),
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) dist_edge queue_set_3) ” &&
  “ ((0 : Int) <= (Znth cur_vertex head_values (0 : Int))) ” &&
  “ ((Znth cur_vertex head_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_heap_edge_loop_refines g source cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) head_values to_values weight_values next_values visited_edge dist_edge queue_set_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_3 queue_size))
  let vs : Int→Prop := fun v=>visited_cur v ∨ v=cur_vertex
  have ha : visited_set_add visited_cur cur_vertex vs := fun _=>Iff.rfl
  have hu : vertex_valid g cur_vertex := by change 0≤cur_vertex ∧ cur_vertex<g.vertex_count;rw [PreH6.1];exact ⟨PreH11,PreH12⟩
  have hd : cur_distance=dist_cell dist_cur cur_vertex := by rw [dist_cell_Znth_0 PreH9.2.2.2.1 PreH10];exact PreH1
  have hh := heap_after_pop_fresh PreH18 hu hd ha PreH17
  have hl := hh.1
  have hr := hh.2
  rcases forward_star_model_head_case_0 PreH6 PreH18 ⟨PreH11,PreH12⟩ with hh | hh
  · apply Automation.orp_intros_left
    Exists visited_cur vs dist_cur queue_set_2
    entailer!
  · obtain ⟨hb1,hb2⟩ := hh
    apply Automation.orp_intros_right
    Exists visited_cur vs dist_cur queue_set_2
    entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_5
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_set_empty queue_set visited_cur visited_edge dist_edge queue_set_2 queue_size cur_vertex cur_distance edge PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX queue_set_3 : (multiset (Int × Int)),
  “ ((Znth edge to_values (0 : Int)) = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ ((Znth edge weight_values (0 : Int)) = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth edge to_values (0 : Int))) ” &&
  “ ((Znth edge to_values (0 : Int)) < vertex_count) ” &&
  “ ((Znth edge to_values (0 : Int)) < 10) ” &&
  “ ((0 : Int) <= (Znth edge weight_values (0 : Int))) ” &&
  “ ((Znth edge weight_values (0 : Int)) <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_edge queue_set_2) ” &&
  “ (dijkstra_heap_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge_2 dist_edge queue_set_2 X) ”
  &&  emp
  obtain ⟨hb,hst,hw⟩ := forward_star_model_edge_bounds PreH18 ⟨PreH15,PreH16⟩
  have hlt : Znth edge to_values 0 < vertex_count := by rw [←PreH6.1];exact hb.2
  have hs10 : Znth edge to_values 0 < 10 := hst.2
  Exists visited_cur visited_edge queue_set_2
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_6
  left
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_set_empty queue_set visited_cur visited_edge dist_edge queue_set_2 queue_size cur_vertex cur_distance edge neighbor edge_weight PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.IntArray.full dist 10 ((@replace_Znth Int) (neighbor) ((cur_distance + edge_weight)) (dist_edge)))
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_2 queue_size)
|--
  EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_after : (List Int), EX queue_set_before : (multiset (Int × Int)), EX queue_set_after : (multiset (Int × Int)),
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size < 100000) ” &&
  “ (queue_size < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count) ” &&
  “ (neighbor < 10) ” &&
  “ ((0 : Int) <= edge_weight) ” &&
  “ (edge_weight <= 1000000000) ” &&
  “ ((cur_distance + edge_weight) = (cur_distance + edge_weight)) ” &&
  “ ((0 : Int) <= (cur_distance + edge_weight)) ” &&
  “ ((cur_distance + edge_weight) <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_after queue_set_before) ” &&
  “ (dijkstra_heap_after_relax_refines g source cur_vertex cur_distance edge neighbor (cur_distance + edge_weight) head_values to_values weight_values next_values visited_edge_2 dist_after queue_set_before X) ” &&
  “ (index_queue_push_result queue_set_before queue_set_after neighbor (cur_distance + edge_weight)) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_after)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_before queue_size)
  subst neighbor
  subst edge_weight
  have he : edge_index edge_count edge := ⟨PreH15,PreH16⟩
  have hne : edge ≠ -1 := by omega
  have hf := current_edge_facts PreH27 PreH25.2.1 (heap_phase_chain PreH26.2.2.2 hne) he
  have hc : cur_distance+Znth edge weight_values 0 < dist_cell dist_edge (Znth edge to_values 0) := by
    rw [dist_cell_Znth_0 PreH25.1.2.2.2.1 hf.target_storage];exact PreH1
  have hb := heap_phase_candidate_bounds PreH27 he hne PreH25 PreH26.2.2.2
  have hl := heap_edge_state_write PreH27 he hne PreH25 PreH26.2.2.2
  have hr := heap_edge_relax PreH27 he hne PreH25 PreH26 hc
  have hp : index_queue_push_result queue_set_2 (multiset_insert queue_set_2 (heap_item (cur_distance+Znth edge weight_values 0) (Znth edge to_values 0))) (Znth edge to_values 0) (cur_distance+Znth edge weight_values 0) := rfl
  unfold store_heap
  Intros keys datas
  pureIntros
  rename_i hheap
  have hcap := heap_queue_edge_capacity_bound PreH27.1 PreH26.2.1
  have hsize := hheap.2.2.1
  have hq : queue_size < 100000 := by omega
  have hqc : queue_size < heap_capacity := by omega
  have hc0 := hb.1
  have hc1 : cur_distance+Znth edge weight_values 0 ≤ 1000000000 := by have hh:=hb.2;change cur_distance+Znth edge weight_values 0 < 1000000000 at hh;omega
  Exists visited_cur visited_edge (replace_Znth (Znth edge to_values 0) (cur_distance+Znth edge weight_values 0) dist_edge) queue_set_2 (multiset_insert queue_set_2 (heap_item (cur_distance+Znth edge weight_values 0) (Znth edge to_values 0)))
  Exists keys datas
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_7_1 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_7_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_7_1
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_set_empty queue_set queue_set_before visited_cur visited_edge dist_after queue_set_after queue_size cur_vertex cur_distance edge neighbor edge_weight candidate PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29
  change (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) ((@multiset_insert (Int × Int)) (queue_set_before) ((heap_item (candidate) (neighbor)))) (queue_size + 1))
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_after)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge : (List Int), EX queue_set_2 : (multiset (Int × Int)),
  “ ((0 : Int) <= (queue_size + 1)) ” &&
  “ ((queue_size + 1) <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge queue_set_2) ” &&
  “ ((Znth edge next_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_heap_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge queue_set_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_2 (queue_size + 1)))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge : (List Int), EX queue_set_2 : (multiset (Int × Int)),
  “ ((0 : Int) <= (queue_size + 1)) ” &&
  “ ((queue_size + 1) <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge queue_set_2) ” &&
  “ ((0 : Int) <= (Znth edge next_values (0 : Int))) ” &&
  “ ((Znth edge next_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_heap_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge queue_set_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_2 (queue_size + 1)))
  subst neighbor
  have hp : index_queue_push_result queue_set_before (multiset_insert queue_set_before (heap_item candidate (Znth edge to_values 0))) (Znth edge to_values 0) candidate := rfl
  have hr := heap_after_relax_push PreH29 ⟨PreH13,PreH14⟩ PreH26.2.1 PreH27 hp
  have hsnext := heap_edge_state_next PreH29 ⟨PreH13,PreH14⟩ PreH26
  have hf := forward_star_model_edge_bounds PreH29 ⟨PreH13,PreH14⟩
  have hv : vertex_valid g (Znth edge to_values 0) := hf.1
  have hi := heap_queue_push_items_valid PreH26.1.2.2.2.2.2 hv ⟨PreH23,PreH24⟩
  have hl : dijkstra_heap_edge_loop_state g source visited_edge cur_vertex cur_distance (Znth edge next_values 0) dist_after (multiset_insert queue_set_before (heap_item candidate (Znth edge to_values 0))) :=
    ⟨⟨hsnext.1.1,hsnext.1.2.1,hsnext.1.2.2.1,hsnext.1.2.2.2.1,hsnext.1.2.2.2.2.1,hi⟩,hsnext.2⟩
  rcases forward_star_model_next_case_0 PreH29 ⟨PreH13,PreH14⟩ with hh | hh
  · apply Automation.orp_intros_left
    Exists visited_cur visited_edge dist_after (multiset_insert queue_set_before (heap_item candidate (Znth edge to_values 0)))
    entailer!
  · obtain ⟨hb1,hb2⟩ := hh
    apply Automation.orp_intros_right
    Exists visited_cur visited_edge dist_after (multiset_insert queue_set_before (heap_item candidate (Znth edge to_values 0)))
    entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_7_2 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_7_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_7_2
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_set_empty queue_set visited_cur visited_edge dist_edge queue_set_2 queue_size cur_vertex cur_distance edge neighbor edge_weight PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_2 queue_size)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_set_3 : (multiset (Int × Int)),
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_set_3) ” &&
  “ ((Znth edge next_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_heap_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_set_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_3 queue_size))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_set_3 : (multiset (Int × Int)),
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_set_3) ” &&
  “ ((0 : Int) <= (Znth edge next_values (0 : Int))) ” &&
  “ ((Znth edge next_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_heap_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_set_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_3 queue_size))
  subst neighbor
  subst edge_weight
  have hd := dist_cell_Znth_0 PreH25.1.2.2.2.1 ⟨PreH19,PreH21⟩
  have hr := heap_edge_skip PreH27 ⟨PreH15,PreH16⟩ (by omega) PreH25 PreH26 (by rw [hd];exact PreH1)
  have hl := heap_edge_state_next PreH27 ⟨PreH15,PreH16⟩ PreH25
  rcases forward_star_model_next_case_0 PreH27 ⟨PreH15,PreH16⟩ with hh | hh
  · apply Automation.orp_intros_left
    Exists visited_cur visited_edge dist_edge queue_set_2
    entailer!
  · obtain ⟨hb1,hb2⟩ := hh
    apply Automation.orp_intros_right
    Exists visited_cur visited_edge dist_edge queue_set_2
    entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_7_3 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_7_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_7_3
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_set_empty queue_set visited_cur visited_edge dist_edge queue_set_2 queue_size cur_vertex cur_distance edge neighbor edge_weight PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_2 queue_size)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_set_3 : (multiset (Int × Int)),
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_set_3) ” &&
  “ ((Znth edge next_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_heap_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_set_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_3 queue_size))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_set_3 : (multiset (Int × Int)),
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_heap_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_set_3) ” &&
  “ ((0 : Int) <= (Znth edge next_values (0 : Int))) ” &&
  “ ((Znth edge next_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_heap_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_set_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set_3 queue_size))
  have hb := heap_phase_candidate_bounds PreH26 ⟨PreH14,PreH15⟩ (by omega) PreH24 PreH25.2.2.2
  rw [←PreH17] at hb
  change 0≤cur_distance+edge_weight ∧ cur_distance+edge_weight<1000000000 at hb
  omega

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_8_1 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_8_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_8_1
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_set_empty queue_set visited_cur visited_edge dist_edge queue_set_2 queue_size cur_vertex cur_distance edge PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX queue_set_3 : (multiset (Int × Int)),
  “ (dijkstra_heap_loop_state g source visited_cur_2 dist_edge queue_set_2) ” &&
  “ (dijkstra_heap_loop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_edge queue_set_2 X) ”
  &&  emp
  subst edge
  have hl := PreH14.1
  have hr := heap_edge_break PreH17 PreH14 PreH16
  Exists visited_edge queue_set_2
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_8_2 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_8_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_8_2
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_set_empty queue_set visited_cur dist_cur queue_set_before queue_set_2 queue_size cur_vertex cur_distance PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX queue_set_3 : (multiset (Int × Int)),
  “ (queue_size <= 100000) ” &&
  “ (dijkstra_heap_loop_state g source visited_cur_2 dist_cur queue_set_2) ” &&
  “ (dijkstra_heap_loop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_cur queue_set_2 X) ”
  &&  emp
  have hu : vertex_valid g cur_vertex := by change 0≤cur_vertex ∧ cur_vertex<g.vertex_count;rw [PreH6.1];exact ⟨PreH11,PreH12⟩
  have hd : cur_distance≠dist_cell dist_cur cur_vertex := by rw [dist_cell_Znth_0 PreH9.2.2.2.1 PreH10];exact PreH1
  have hh := heap_after_pop_stale hu hd PreH17
  have hl := hh.1
  have hr := hh.2
  Exists visited_cur queue_set_2
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_entail_wit_9 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_9 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_entail_wit_9
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_set_empty visited_cur dist_cur queue_set queue_size PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  change (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) queue_set queue_size)
|--
  EX visited_out : (Int -> Prop), EX queue_set_out : (multiset (Int × Int)),
  “ (queue_size = (0 : Int)) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_heap_loop_state g source visited_out dist_cur queue_set_out) ” &&
  “ (dijkstra_heap_loop_refines g source head_values to_values weight_values next_values visited_out dist_cur queue_set_out X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (graph_state_model (g) (visited_out) (dist_cur)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (naive_C_Rules.IntArray.undef_full ( &( "queue_key" ) ) 100000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_data" ) ) 100000)
  subst queue_size
  simp only [Int.zero_mul,Int.add_zero]
  unfold store_heap
  Intros keys datas
  pureIntros
  rename_i hheap
  have hnil : mlist queue_set=[] := by
    have hh:=hheap.2.2.1
    change Zlength (mlist queue_set)=0 at hh
    exact List.length_eq_zero_iff.mp (by change ((mlist queue_set).length : Int)=0 at hh;omega)
  have hkeys : keys=[] := List.length_eq_zero_iff.mp (by have hh:=hheap.2.2.2.1;change (keys.length : Int)=0 at hh;omega)
  have hdatas : datas=[] := List.length_eq_zero_iff.mp (by have hh:=hheap.2.2.2.2.1;change (datas.length : Int)=0 at hh;omega)
  subst keys;subst datas
  have hr := heap_loop_refines_empty hnil PreH10
  Exists visited_cur queue_set
  entailer!
  change heap_tail (&("queue_key")) 0 ** (naive_C_Rules.IntArray.full (&("queue_data")) 0 [] ** heap_tail (&("queue_data")) 0) |-- _
  sep_apply (naive_C_Rules.IntArray.full_empty (&("queue_data")) 0).1
  have hk : heap_tail (&("queue_key")) 0 |-- naive_C_Rules.IntArray.undef_seg (&("queue_key")) 0 heap_capacity :=
    heap_tail_to_undef_seg _ _ ⟨by decide,by decide⟩
  have hd : heap_tail (&("queue_data")) 0 |-- naive_C_Rules.IntArray.undef_seg (&("queue_data")) 0 heap_capacity :=
    heap_tail_to_undef_seg _ _ ⟨by decide,by decide⟩
  sep_apply hk
  sep_apply hd
  sep_apply (naive_C_Rules.IntArray.undef_seg_to_undef_full (&("queue_key")) 0 heap_capacity)
  sep_apply (naive_C_Rules.IntArray.undef_seg_to_undef_full (&("queue_data")) 0 heap_capacity)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  change naive_C_Rules.IntArray.undef_full (&("queue_data")) 100000 ** (naive_C_Rules.IntArray.undef_full (&("queue_key")) 100000 ** (“ True ” && emp)) |--
    naive_C_Rules.IntArray.undef_full (&("queue_key")) 100000 ** naive_C_Rules.IntArray.undef_full (&("queue_data")) 100000
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_partial_solve_wit_1_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_partial_solve_wit_1_pure
  right
  intro g head_values to_values weight_values next_values dist0 X vertex_count source edge_count head «to» weight next dist PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist0)
|--
  “ ((0 : Int) < vertex_count) ” &&
  “ (vertex_count <= 10) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source < vertex_count) ”
  have hb := graph_has_size_vertex_valid_bounds PreH7 PreH8
  have hn := graph_has_size_bounds PreH7
  have hn10 : vertex_count ≤ 10 := hn.2
  entailer!

theorem proof_of_dijkstra_linked_forward_star_index_queue_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_goal.dijkstra_linked_forward_star_index_queue_low_level_spec_entail_high_level_spec
  intro g dist0 vertex_count source edge_count head «to» weight next dist
  change (“ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (shortest_path_relaxation_bounded g source 1000000000) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ ((0 : Int) <= edge_count) ” &&
  “ (edge_count <= 100000) ” &&
  “ (vector_shape dist0) ”
  &&  (GraphForwardStar.store_graph g edge_count head «to» weight next)
  ** (naive_C_Rules.IntArray.full dist 10 dist0))
|--
  EX g_2 : G,
  EX head_values : (List Int),
  EX to_values : (List Int),
  EX weight_values : (List Int),
  EX next_values : (List Int),
  EX dist0_2 : (List Int),
  EX X : (Unit -> (state -> Prop)),
  (“ (graph_has_size g_2 vertex_count) ” &&
  “ (vertex_valid g_2 source) ” &&
  “ (nonnegative_edges g_2) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ ((0 : Int) <= edge_count) ” &&
  “ (edge_count <= 100000) ” &&
  “ (dijkstra_heap_lfs_initial_refines g_2 source head_values to_values weight_values next_values X) ” &&
  “ (vector_shape dist0_2) ” &&
  “ (forward_star_model g_2 edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist0_2))
  **
  (  (EX visited_out : (Int -> Prop), EX dist_out_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (graph_state_model (g_2) (visited_out) (dist_out_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_out_2))
  -*
  (EX dist_out : (List Int),
  “ (dijkstra_shortest_dist g source dist_out) ”
  &&  (GraphForwardStar.store_graph g edge_count head «to» weight next)
  ** (naive_C_Rules.IntArray.full dist 10 dist_out)))
  unfold GraphForwardStar.store_graph
  Intros hv tv wv nv
  pureIntros
  have hg : graph_has_size g vertex_count := by assumption
  have hm : forward_star_model g edge_count hv tv wv nv := by assumption
  have hs : vertex_valid g source := by assumption
  have hn : nonnegative_edges g := by assumption
  have hb : shortest_path_relaxation_bounded g source DijkstraGraph.infinity := by assumption
  have hr : dijkstra_heap_lfs_initial_refines g source hv tv wv nv (DijkstraPost g source) := by
    refine ⟨⟨initial_state source,rfl,?_⟩,hb⟩
    intro a t hc
    exact dijkstra_heap_program_correct hm hs hn hb _ _ _ rfl hc
  rw [hg.1]
  Exists g hv tv wv nv dist0 (DijkstraPost g source)
  entailer!
  apply Automation.apply_sepcon_adjoint_rule
  Intros visited_out dist_out
  pureIntros
  have hsafe : safeExec (graph_state_model g visited_out dist_out) (MonadLib.StateRelMonad.ret ()) (DijkstraPost g source) := by assumption
  obtain ⟨s,hmodel,hsafe⟩ := hsafe
  have hresult : dijkstra_shortest_dist g source dist_out := hsafe () s ⟨rfl,rfl⟩ dist_out hmodel.1
  Exists dist_out hv tv wv nv
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_proof_manual
