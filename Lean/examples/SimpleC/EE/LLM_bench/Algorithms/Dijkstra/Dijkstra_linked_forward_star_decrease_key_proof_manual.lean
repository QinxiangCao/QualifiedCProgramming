import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_proof_auto

import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_correctness

set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_proof_manual














open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open DijkstraLinkedForwardStar DijkstraDecreaseKey MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
set_option maxRecDepth 4000
set_option maxHeartbeats 300000
-- Keep fixed-capacity queue arrays atomic; use explicit array lemmas below.
attribute [local irreducible] SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.full
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.seg
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_full
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ArrayLib.undef_seg

theorem proof_of_dijkstra_linked_forward_star_init_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_init_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_init_entail_wit_1
  right
  intro dist0 vertex_count source PreH1 PreH2 PreH3 PreH4 PreH5
  change TT && emp 
|--
  “ (dist_init_loop (0 : Int) dist0) ”
  &&  emp
  have hh := dist_init_loop_start PreH5
  entailer!

theorem proof_of_dijkstra_linked_forward_star_init_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_init_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_init_entail_wit_2
  right
  intro vertex_count source dist_cur i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8
  change TT && emp 
|--
  “ (dist_init_loop (i + 1) ((@replace_Znth Int) (i) (1000000000) (dist_cur))) ”
  &&  emp
  have hh := dist_init_loop_step PreH1 PreH8
  entailer!

theorem proof_of_dijkstra_linked_forward_star_init_return_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_init_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_init_return_wit_1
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

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_1 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_1
  right
  intro g head_values to_values weight_values next_values dist0 X vertex_count source edge_count dist1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  change (naive_C_Rules.IntArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_key" ) ) 100000)
|--
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  (naive_C_Rules.IntArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (naive_C_Rules.IntArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  simp only [Int.zero_mul,Int.add_zero]
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("queue_key")) 100000)
  sep_apply (naive_C_Rules.IntArray.undef_full_to_undef_seg (&("queue_data")) 100000)
  have hh : repeat_Z (-1 : Int) 0 = [] := rfl
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_2 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_2
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count dist_init i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  change TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ”
  &&  emp
  have hh : repeat_Z (-1 : Int) i ++ [-1] = repeat_Z (-1) (i+1) := (naive_C_Rules.repeat_Z_tail (-1) i PreH2).symm
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_3 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_3
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count dist_init i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
  change (naive_C_Rules.IntArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (naive_C_Rules.IntArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (naive_C_Rules.IntArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Int) ((-1)) (i)))
|--
  EX visited_init : (Int -> Prop), EX queue_map_initial_after : partial_map,
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_init_dist vertex_count source dist_init) ” &&
  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (visited_set_empty visited_init) ” &&
  “ (partial_map_absent partial_map_empty source) ” &&
  “ (dk_map_queue_push_result partial_map_empty queue_map_initial_after source (0 : Int)) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 partial_map_empty (0 : Int))
  have hi : i=10 := by omega
  subst i
  simp only [Int.zero_mul,Int.add_zero]
  have hempty : visited_set_empty (fun _ : Int=>False) := fun _=>id
  have ha : partial_map_absent partial_map_empty source := rfl
  have hpush : dk_map_queue_push_result partial_map_empty (singleton_source_map source) source 0 := rfl
  have hp := heap_representation_empty 10 (by omega)
  Exists (fun _ : Int=>False) (singleton_source_map source)
  unfold store_heap
  Exists ([] : List Int) ([] : List Int) (repeat_Z (-1 : Int) 10)
  entailer_pure
  change naive_C_Rules.IntArray.undef_seg (&("queue_key")) 0 100000 **
    (naive_C_Rules.IntArray.undef_seg (&("queue_data")) 0 100000 **
    naive_C_Rules.IntArray.full (&("queue_pos")) 10 (repeat_Z (-1) 10)) |--
    naive_C_Rules.IntArray.full (&("queue_key")) 0 [] **
    (naive_C_Rules.IntArray.undef_seg (&("queue_key")) 0 100000 **
    (naive_C_Rules.IntArray.full (&("queue_data")) 0 [] **
    (naive_C_Rules.IntArray.undef_seg (&("queue_data")) 0 100000 **
    naive_C_Rules.IntArray.full (&("queue_pos")) 10 (repeat_Z (-1) 10))))
  sep_apply_right (naive_C_Rules.IntArray.full_empty (&("queue_key")) 0).2
  sep_apply_right (naive_C_Rules.IntArray.full_empty (&("queue_data")) 0).2
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_4 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_4
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_map_empty visited_init dist_init queue_map_initial_after queue_size PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change TT && emp 
|--
  EX visited_cur : (Int -> Prop), EX queue_map : partial_map,
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= 100000) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_cur dist_init (partial_map_add (partial_map_empty) (source) ((0 : Int)))) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_init (partial_map_add (partial_map_empty) (source) ((0 : Int))) X) ”
  &&  emp
  subst queue_map_empty
  have hp : dk_map_queue_push_result partial_map_empty (partial_map_add partial_map_empty source 0) source 0 := rfl
  have hl := dijkstra_dk_initial_loop_state PreH2 PreH14.1 PreH3 PreH4 PreH10 PreH8 hp
  have hr := dijkstra_dk_lfs_initial_to_loop_refines PreH2 PreH3 PreH10 PreH8 hp PreH9
  Exists visited_init (partial_map_add partial_map_empty source 0)
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_5 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_5
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_map_empty queue_map visited_cur dist_cur queue_size popped key_out_v data_out_v PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
  change TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX queue_map_before : partial_map, EX queue_map_2 : partial_map,
  “ ((0 : Int) <= (queue_size - 1)) ” &&
  “ ((queue_size - 1) < 100000) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_cur queue_map_before) ” &&
  “ (storage_index (item_data (popped))) ” &&
  “ ((0 : Int) <= (item_data (popped))) ” &&
  “ ((item_data (popped)) < vertex_count) ” &&
  “ ((item_data (popped)) < 10) ” &&
  “ ((0 : Int) <= (item_key (popped))) ” &&
  “ ((item_key (popped)) <= 1000000000) ” &&
  “ (dk_map_queue_pop_result queue_map_before (partial_map_remove (queue_map) ((item_data (popped)))) (item_data (popped)) (item_key (popped))) ” &&
  “ (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_cur (partial_map_remove (queue_map) ((item_data (popped)))) (item_data (popped)) (item_key (popped)) X) ”
  &&  emp
  rcases popped with ⟨key,vertex⟩
  have hpop : dk_map_queue_pop_result queue_map (partial_map_remove queue_map vertex) vertex key := ⟨PreH3,rfl⟩
  have hb := dijkstra_dk_map_pop_result_bounds PreH9 PreH12 hpop
  have hr := dijkstra_dk_map_loop_refines_pop hpop PreH12 PreH13
  have hvertex : vertex<10 := hb.1.2
  have hkey : key≤1000000000 := hb.2.2.2
  Exists visited_cur queue_map (partial_map_remove queue_map vertex)
  simp only [item_key,item_data,heap_item]
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_6 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_6
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_map_empty queue_map visited_cur dist_cur queue_map_before queue_map_2 queue_size cur_vertex cur_distance PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge : (Int -> Prop), EX dist_edge : (List Int), EX queue_map_3 : partial_map,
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
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) dist_edge queue_map_3) ” &&
  “ ((Znth cur_vertex head_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) head_values to_values weight_values next_values visited_edge dist_edge queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge : (Int -> Prop), EX dist_edge : (List Int), EX queue_map_3 : partial_map,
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
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) dist_edge queue_map_3) ” &&
  “ ((0 : Int) <= (Znth cur_vertex head_values (0 : Int))) ” &&
  “ ((Znth cur_vertex head_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) head_values to_values weight_values next_values visited_edge dist_edge queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))
  let vs : Int → Prop := fun v => visited_cur v ∨ v = cur_vertex
  have ha : visited_set_add visited_cur cur_vertex vs := fun _ => Iff.rfl
  have hu : vertex_valid g cur_vertex := by
    change 0 ≤ cur_vertex ∧ cur_vertex < g.vertex_count
    rw [PreH5.1]; exact ⟨PreH10,PreH11⟩
  have hl := dijkstra_dk_map_after_pop_edge_loop_state PreH17 hu ha PreH16
  have hr := dijkstra_dk_map_after_pop_refines_to_edge_loop PreH17 hu ha PreH16
  rcases forward_star_model_head_case_0 PreH5 PreH17 ⟨PreH10,PreH11⟩ with hh | hh
  · apply Automation.orp_intros_left
    Exists visited_cur vs dist_cur queue_map_2
    entailer!
  · obtain ⟨hb1,hb2⟩ := hh
    apply Automation.orp_intros_right
    Exists visited_cur vs dist_cur queue_map_2
    entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_7 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_7
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_map_empty queue_map visited_cur visited_edge dist_edge queue_map_2 queue_size cur_vertex cur_distance edge PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
  change TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX queue_map_3 : partial_map,
  “ ((Znth edge to_values (0 : Int)) = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ ((Znth edge weight_values (0 : Int)) = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth edge to_values (0 : Int))) ” &&
  “ ((Znth edge to_values (0 : Int)) < vertex_count) ” &&
  “ ((Znth edge to_values (0 : Int)) < 10) ” &&
  “ ((0 : Int) <= (Znth edge weight_values (0 : Int))) ” &&
  “ ((Znth edge weight_values (0 : Int)) <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_edge queue_map_2) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge_2 dist_edge queue_map_2 X) ”
  &&  emp
  obtain ⟨hb,hst,hw⟩ := forward_star_model_edge_bounds PreH18 ⟨PreH15,PreH16⟩
  have hlt : Znth edge to_values 0 < vertex_count := by rw [←PreH6.1];exact hb.2
  have hs10 : Znth edge to_values 0 < 10 := hst.2
  Exists visited_cur visited_edge queue_map_2
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_8 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_8 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_8
  left
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_map_empty queue_map visited_cur visited_edge dist_edge queue_map_2 queue_size cur_vertex cur_distance edge neighbor edge_weight PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.IntArray.full dist 10 ((@replace_Znth Int) (neighbor) ((cur_distance + edge_weight)) (dist_edge)))
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_after : (List Int), EX queue_map_before : partial_map, EX queue_map_after : partial_map, EX queue_size_after : Int,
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
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_after queue_map_before) ” &&
  “ (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor (cur_distance + edge_weight) head_values to_values weight_values next_values visited_edge_2 dist_after queue_map_before X) ” &&
  “ (partial_map_update_or_add_pre queue_map_before neighbor (cur_distance + edge_weight)) ” &&
  “ (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor (cur_distance + edge_weight)) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_after)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_before queue_size)
  subst neighbor
  subst edge_weight
  have he : edge_index edge_count edge := ⟨PreH15,PreH16⟩
  have hne : edge ≠ -1 := by omega
  have hf := current_edge_facts PreH27 PreH25.2.1 (dijkstra_dk_phase_chain PreH26.2.2 hne) he
  have hc : cur_distance + Znth edge weight_values 0 < dist_cell dist_edge (Znth edge to_values 0) := by
    rw [dist_cell_Znth_0 PreH25.1.2.2.2.1 hf.target_storage];exact PreH1
  have hb := dijkstra_dk_map_edge_phase_candidate_bounds PreH27 he hne PreH25 PreH26.2.2
  have hn := dijkstra_dk_map_edge_phase_relax_neighbor_unvisited PreH27 he hne PreH25 PreH26.2.2 hc
  have hpre := map_queue_exact_update_or_push_pre hf.target_valid hn PreH26.2.1 hc
  have hl := dijkstra_dk_edge_loop_state_write PreH27 he hne PreH25 PreH26.2.2
  have hr := dijkstra_dk_map_edge_loop_refines_relax_to_after_relax PreH27 he hne PreH25 PreH26 hc
  obtain ⟨n_after,hsize⟩ : ∃n,partial_map_update_or_add_size queue_map_2 queue_size n (Znth edge to_values 0) (cur_distance+Znth edge weight_values 0) := by
    rcases hpre with hh | hh
    · exact ⟨queue_size+1,Or.inl ⟨hh,rfl⟩⟩
    · exact ⟨queue_size,Or.inr ⟨hh,rfl⟩⟩
  have hupdate : dk_map_queue_update_or_push_result queue_map_2 (partial_map_update_or_add queue_map_2 (Znth edge to_values 0) (cur_distance+Znth edge weight_values 0)) queue_size n_after (Znth edge to_values 0) (cur_distance+Znth edge weight_values 0) := ⟨hsize,rfl⟩
  unfold store_heap
  Intros keys datas poses
  pureIntros
  rename_i hheap
  have hcap := heap_representation_size_le_bound hheap
  have hq : queue_size < 100000 := by omega
  have hqc : queue_size < heap_capacity := by omega
  have hc0 := hb.1
  have hc1 : cur_distance+Znth edge weight_values 0 ≤ 1000000000 := by have hh:=hb.2;change cur_distance+Znth edge weight_values 0 < 1000000000 at hh;omega
  Exists visited_cur visited_edge (replace_Znth (Znth edge to_values 0) (cur_distance+Znth edge weight_values 0) dist_edge) queue_map_2 (partial_map_update_or_add queue_map_2 (Znth edge to_values 0) (cur_distance+Znth edge weight_values 0)) n_after
  Exists keys datas poses
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_1 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_9_1 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_9_1
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_map_empty queue_map queue_map_before visited_cur visited_edge dist_after queue_map_after queue_size_after queue_size cur_vertex cur_distance edge neighbor edge_weight candidate n_after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31
  change (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 (partial_map_update_or_add (queue_map_before) (neighbor) (candidate)) n_after)
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_after)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge : (List Int), EX queue_map_2 : partial_map,
  “ ((0 : Int) <= n_after) ” &&
  “ (n_after <= 100000) ” &&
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
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge queue_map_2) ” &&
  “ ((Znth edge next_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 n_after))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge : (List Int), EX queue_map_2 : partial_map,
  “ ((0 : Int) <= n_after) ” &&
  “ (n_after <= 100000) ” &&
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
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge queue_map_2) ” &&
  “ ((0 : Int) <= (Znth edge next_values (0 : Int))) ” &&
  “ ((Znth edge next_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 n_after))
  have hm : dk_map_queue_update_or_push_result_any queue_map_before (partial_map_update_or_add queue_map_before neighbor candidate) neighbor candidate := ⟨queue_size,n_after,PreH1,rfl⟩
  have hr := dijkstra_dk_map_after_relax_refines_update_to_edge_loop PreH28 hm
  have hl := dijkstra_dk_edge_loop_state_after_update PreH31 ⟨PreH14,PreH15⟩ PreH27 PreH28 hm
  have hbounds : 0 ≤ n_after ∧ n_after ≤ 100000 := by
    rcases PreH1 with ⟨_,hh⟩ | ⟨_,hh⟩ <;> omega
  rcases forward_star_model_next_case_0 PreH31 ⟨PreH14,PreH15⟩ with hh | hh
  · apply Automation.orp_intros_left
    Exists visited_cur visited_edge dist_after (partial_map_update_or_add queue_map_before neighbor candidate)
    entailer!
  · obtain ⟨hb1,hb2⟩ := hh
    apply Automation.orp_intros_right
    Exists visited_cur visited_edge dist_after (partial_map_update_or_add queue_map_before neighbor candidate)
    entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_2 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_9_2 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_9_2
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_map_empty queue_map visited_cur visited_edge dist_edge queue_map_2 queue_size cur_vertex cur_distance edge neighbor edge_weight PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27
  change (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_map_3 : partial_map,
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
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_map_3) ” &&
  “ ((Znth edge next_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_map_3 : partial_map,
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
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_map_3) ” &&
  “ ((0 : Int) <= (Znth edge next_values (0 : Int))) ” &&
  “ ((Znth edge next_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))
  subst neighbor
  subst edge_weight
  have hd := dist_cell_Znth_0 PreH25.1.2.2.2.1 ⟨PreH19,PreH21⟩
  have hr := dijkstra_dk_map_edge_loop_refines_no_relax_to_next PreH27 ⟨PreH15,PreH16⟩ (by omega) PreH25 PreH26 (by rw [hd];exact PreH1)
  have hl := dijkstra_dk_map_edge_loop_state_next PreH27 ⟨PreH15,PreH16⟩ PreH25
  rcases forward_star_model_next_case_0 PreH27 ⟨PreH15,PreH16⟩ with hh | hh
  · apply Automation.orp_intros_left
    Exists visited_cur visited_edge dist_edge queue_map_2
    entailer!
  · obtain ⟨hb1,hb2⟩ := hh
    apply Automation.orp_intros_right
    Exists visited_cur visited_edge dist_edge queue_map_2
    entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_3 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_9_3 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_9_3
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_map_empty queue_map visited_cur visited_edge dist_edge queue_map_2 queue_size cur_vertex cur_distance edge neighbor edge_weight PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26
  change (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_map_3 : partial_map,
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
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_map_3) ” &&
  “ ((Znth edge next_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_map_3 : partial_map,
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
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_map_3) ” &&
  “ ((0 : Int) <= (Znth edge next_values (0 : Int))) ” &&
  “ ((Znth edge next_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))
  have hb := dijkstra_dk_map_edge_phase_candidate_bounds PreH26 ⟨PreH14,PreH15⟩ (by omega) PreH24 PreH25.2.2
  rw [←PreH17] at hb
  change 0 ≤ cur_distance + edge_weight ∧ cur_distance + edge_weight < 1000000000 at hb
  omega

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_10 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_10 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_10
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_map_empty queue_map visited_cur visited_edge dist_edge queue_map_2 queue_size cur_vertex cur_distance edge PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
  change TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX queue_map_3 : partial_map,
  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_edge queue_map_2) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_edge queue_map_2 X) ”
  &&  emp
  subst edge
  have hl := PreH14.1
  have hr := dijkstra_dk_map_edge_loop_refines_break_to_loop PreH17 PreH14 PreH16
  Exists visited_edge queue_map_2
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_11 : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_11 := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_entail_wit_11
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count queue_map_empty visited_cur dist_cur queue_map queue_size PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
  change (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
|--
  EX visited_out : (Int -> Prop), EX queue_map_out : partial_map,
  “ (queue_size = (0 : Int)) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_out dist_cur queue_map_out) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_out dist_cur queue_map_out X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (graph_state_model (g) (visited_out) (dist_cur)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (naive_C_Rules.IntArray.undef_full ( &( "queue_key" ) ) 100000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (naive_C_Rules.IntArray.undef_full ( &( "queue_pos" ) ) 10)
  subst queue_size
  simp only [Int.zero_mul,Int.add_zero]
  unfold store_heap
  Intros keys datas poses
  pureIntros
  rename_i hheap
  have hempty : partial_map_is_empty queue_map := by
    intro v k hp
    obtain ⟨i,hb,_,_⟩ := hheap.2.2.1.2.2.2.2 v k hp
    omega
  have hs := dijkstra_dk_map_loop_refines_empty_to_return hempty PreH10
  have hk : keys=[] := List.length_eq_zero_iff.mp (by have hh:=hheap.2.2.1.1;change (keys.length : Int)=0 at hh;omega)
  have hd : datas=[] := List.length_eq_zero_iff.mp (by have hh:=hheap.2.2.1.2.1;change (datas.length : Int)=0 at hh;omega)
  subst keys;subst datas
  Exists visited_cur queue_map
  entailer!
  change naive_C_Rules.IntArray.undef_seg (&("queue_key")) 0 100000 **
    (naive_C_Rules.IntArray.undef_seg (&("queue_data")) 0 100000 **
      naive_C_Rules.IntArray.full (&("queue_pos")) 10 poses) |-- _
  sep_apply (naive_C_Rules.IntArray.full_to_undef_full (&("queue_pos")) 10 poses)
  sep_apply (naive_C_Rules.IntArray.undef_seg_to_undef_full (&("queue_key")) 0 100000)
  sep_apply (naive_C_Rules.IntArray.undef_seg_to_undef_full (&("queue_data")) 0 100000)
  simp only [Int.zero_mul,Int.add_zero,Int.sub_zero]
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure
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

theorem proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure
  right
  intro g head_values to_values weight_values next_values X vertex_count source edge_count head «to» weight next dist queue_map_empty visited_init dist_init queue_map_initial_after queue_size PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22
  change ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (naive_C_Rules.IntArray.full head vertex_count head_values)
  ** (naive_C_Rules.IntArray.full «to» edge_count to_values)
  ** (naive_C_Rules.IntArray.full weight edge_count weight_values)
  ** (naive_C_Rules.IntArray.full next edge_count next_values)
  ** (naive_C_Rules.IntArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ ((0 : Int) <= source) ” &&
  “ (source < 10) ”
  have hb := graph_has_size_vertex_valid_storage PreH10 PreH11
  have hs0 := hb.1
  have hs10 : source < 10 := hb.2
  entailer!

theorem proof_of_dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec : SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec := by
  unfold SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal.dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec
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
  “ (dijkstra_dk_lfs_initial_refines g_2 source head_values to_values weight_values next_values X) ” &&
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
  have hr : dijkstra_dk_lfs_initial_refines g source hv tv wv nv (DijkstraPost g source) := by
    refine ⟨⟨initial_state source,rfl,?_⟩,hb⟩
    intro a t hc
    exact dijkstra_dk_program_correct hm hs hn hb _ _ _ rfl hc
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

end SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_proof_manual
