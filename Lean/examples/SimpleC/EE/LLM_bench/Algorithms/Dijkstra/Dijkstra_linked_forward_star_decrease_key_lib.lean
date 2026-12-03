import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_common_lib
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
namespace DijkstraDecreaseKey
open AUXLib DijkstraGraph DijkstraLinkedForwardStar MonadLib.StateRelMonad
open MonadLib (CntOrBrk)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
open scoped MonadLib.MonadNotation
noncomputable section
def partial_map_empty:partial_map:=fun _=>none
def partial_map_is_empty (M:partial_map):Prop:=∀v k,¬partial_map_present M v k
def dk_map_queue_push_result (before after:partial_map) (vertex distance:Int):Prop:=after=partial_map_add before vertex distance
def dk_map_queue_pop_result (before after:partial_map) (vertex distance:Int):Prop:=
  partial_map_minimum before (heap_item distance vertex) ∧ after=partial_map_remove before vertex
def dk_map_queue_update_or_push_result (before after:partial_map) (size_before size_after vertex distance:Int):Prop:=
  partial_map_update_or_add_size before size_before size_after vertex distance ∧ after=partial_map_update_or_add before vertex distance
def dk_map_queue_update_or_push_result_any (before after:partial_map) (vertex distance:Int):Prop:=
  ∃a b,dk_map_queue_update_or_push_result before after a b vertex distance
def map_queue_items_valid (g:G) (M:partial_map):Prop:=
  ∀v k,partial_map_present M v k→DijkstraLinkedForwardStar.vertex_valid g v ∧ 0≤k ∧ k≤infinity
def map_queue_exact_unvisited_dist (g:G) (vs:Int→Prop) (values:List Int) (M:partial_map):Prop:=
  (∀v k,partial_map_present M v k→DijkstraLinkedForwardStar.vertex_valid g v ∧ ¬vs v ∧ k=dist_cell values v ∧ 0≤k ∧ k<infinity) ∧
  ∀v,DijkstraLinkedForwardStar.vertex_valid g v→¬vs v→dist_cell values v<infinity→partial_map_present M v (dist_cell values v)
def dijkstra_dk_map_loop_state (g:G) (src:Int) (_vs:Int→Prop) (values:List Int) (M:partial_map):Prop:=
  graph_wf g ∧ DijkstraLinkedForwardStar.vertex_valid g src ∧ nonnegative_edges g ∧ vector_shape values ∧ dist_values_safe values ∧ map_queue_items_valid g M
def dijkstra_dk_map_edge_loop_state (g:G) (src:Int) (vs:Int→Prop) (u d e:Int) (values:List Int) (M:partial_map):Prop:=
  dijkstra_dk_map_loop_state g src vs values M ∧ DijkstraLinkedForwardStar.vertex_valid g u ∧ dist_cell values u=d ∧ -1≤e
def dk_map_queue_pop_choice (M:partial_map):program state ((partial_map×Int)×Int):=
  get (fun _ r=>dk_map_queue_pop_result M r.1.1 r.1.2 r.2)
def dk_map_queue_update_or_push_choice (M:partial_map) (v d:Int):program state partial_map:=
  get (fun _ M'=>dk_map_queue_update_or_push_result_any M M' v d)
def dijkstra_dk_lfs_edge_body (_hv tv wv nv:List Int) (_u d:Int) (acc:Int×partial_map):program state (CntOrBrk (Int×partial_map) partial_map):=
  let e:=acc.1
  let M:=acc.2
  choice (test (fun _=>e= -1) ;; ret (.by_break M))
    (test (fun _=>e≠ -1) ;;
      let v:=Znth e tv 0
      let w:=Znth e wv 0
      let candidate:=d+w
      let next:=Znth e nv 0
      choice
        (test (fun s=>0≤w ∧ d≤infinity-w ∧ candidate<state_distance_cell v s) ;;
          update' (set_state_distance v candidate) ;;
          M' <- dk_map_queue_update_or_push_choice M v candidate ;;
          ret (.by_continue (next,M')))
        (test (fun s=>w<0 ∨ d>infinity-w ∨ candidate≥state_distance_cell v s) ;;
          ret (.by_continue (next,M))))
def dijkstra_dk_lfs_edge_loop (hv tv wv nv:List Int) (u d e:Int) (M:partial_map):program state partial_map:=
  repeat_break (dijkstra_dk_lfs_edge_body hv tv wv nv u d) (e,M)
def dijkstra_dk_lfs_loop_body (hv tv wv nv:List Int) (M:partial_map):program state (CntOrBrk partial_map Unit):=
  choice (test (fun _=>partial_map_is_empty M) ;; ret (.by_break ()))
    (test (fun _=>¬partial_map_is_empty M) ;;
      r <- dk_map_queue_pop_choice M ;;
      update' (set_state_visited r.1.2) ;;
      M' <- dijkstra_dk_lfs_edge_loop hv tv wv nv r.1.2 r.2 (Znth r.1.2 hv 0) r.1.1 ;;
      ret (.by_continue M'))
def dijkstra_dk_lfs_loop (hv tv wv nv:List Int) (M:partial_map):program state Unit:=
  repeat_break (dijkstra_dk_lfs_loop_body hv tv wv nv) M
def singleton_source_map (src:Int):partial_map:=partial_map_add partial_map_empty src 0
def dijkstra_dk_lfs_program (src:Int) (hv tv wv nv:List Int):program state Unit:=
  dijkstra_dk_lfs_loop hv tv wv nv (singleton_source_map src)
def dijkstra_dk_lfs_edge_loop_after_body_cont (hv tv wv nv:List Int) (u d:Int) (r:CntOrBrk (Int×partial_map) partial_map):program state Unit:=
  M' <- (match r with
    | .by_continue acc=>repeat_break (dijkstra_dk_lfs_edge_body hv tv wv nv u d) acc
    | .by_break M=>ret M) ;;
  dijkstra_dk_lfs_loop hv tv wv nv M'
def dijkstra_dk_lfs_edge_loop_cont (hv tv wv nv:List Int) (u d e:Int) (M:partial_map):program state Unit:=
  M' <- dijkstra_dk_lfs_edge_loop hv tv wv nv u d e M ;;
  dijkstra_dk_lfs_loop hv tv wv nv M'
def dijkstra_dk_lfs_after_pop_cont (hv tv wv nv:List Int) (M:partial_map) (u d:Int):program state Unit:=
  update' (set_state_visited u) ;;
  M' <- dijkstra_dk_lfs_edge_loop hv tv wv nv u d (Znth u hv 0) M ;;
  dijkstra_dk_lfs_loop hv tv wv nv M'
def dijkstra_dk_map_loop_phase_state (g:G) (src:Int) (vs:Int→Prop) (values:List Int) (M:partial_map):Prop:=
  (visited_set_empty vs ∧ dijkstra_init_dist g.vertex_count src values ∧ shortest_path_relaxation_bounded g src infinity ∧ M=singleton_source_map src) ∨
  (visited_set_valid g vs ∧ shortest_path_relaxation_bounded g src infinity ∧ dijkstra_math_invariant g src vs values)
def dijkstra_dk_map_edge_phase_state (g:G) (src u d e:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (_M:partial_map):Prop:=
  (0≤d ∧ d<infinity) ∧
  (((∀v,vs v↔v=src) ∧ shortest_path_relaxation_bounded g src infinity ∧ u=src ∧ d=0 ∧
    (e= -1 ∨ next_chain nv (Znth src hv (-1)) e) ∧
    dijkstra_first_step_math_state g src (forward_star_done_edge_set hv tv wv nv src e) values) ∨
   (∃before base,visited_set_valid g before ∧ shortest_path_relaxation_bounded g src infinity ∧
    visited_set_add before u vs ∧ d=dist_cell base u ∧ (e= -1 ∨ next_chain nv (Znth u hv (-1)) e) ∧
    dijkstra_edge_math_state g src before vs u base (forward_star_done_edge_set hv tv wv nv u e) values))
def dijkstra_dk_map_loop_refines (g:G) (src:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (M:partial_map) (X:Unit→state→Prop):Prop:=
  safeExec (graph_state_model g vs values) (dijkstra_dk_lfs_loop hv tv wv nv M) X ∧
  map_queue_exact_unvisited_dist g vs values M ∧ dijkstra_dk_map_loop_phase_state g src vs values M
def dijkstra_dk_map_after_pop_refines (g:G) (src:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (M:partial_map) (u d:Int) (X:Unit→state→Prop):Prop:=
  safeExec (graph_state_model g vs values) (dijkstra_dk_lfs_after_pop_cont hv tv wv nv M u d) X ∧
  ∃before,dijkstra_dk_map_loop_state g src vs values before ∧ map_queue_exact_unvisited_dist g vs values before ∧
    dk_map_queue_pop_result before M u d ∧ dijkstra_dk_map_loop_phase_state g src vs values before
def dijkstra_dk_map_edge_loop_refines (g:G) (src u d e:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (M:partial_map) (X:Unit→state→Prop):Prop:=
  safeExec (graph_state_model g vs values) (dijkstra_dk_lfs_edge_loop_cont hv tv wv nv u d e M) X ∧
  map_queue_exact_unvisited_dist g vs values M ∧ dijkstra_dk_map_edge_phase_state g src u d e hv tv wv nv vs values M
def dijkstra_dk_lfs_initial_refines (g:G) (src:Int) (hv tv wv nv:List Int) (X:Unit→state→Prop):Prop:=
  safeExec (fun s=>s=initial_state src) (dijkstra_dk_lfs_program src hv tv wv nv) X ∧ shortest_path_relaxation_bounded g src infinity
def dijkstra_dk_map_after_relax_refines (g:G) (src u d e v candidate:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (M:partial_map) (X:Unit→state→Prop):Prop:=
  safeExec (graph_state_model g vs values)
    (M' <- dk_map_queue_update_or_push_choice M v candidate ;; dijkstra_dk_lfs_edge_loop_cont hv tv wv nv u d (Znth e nv 0) M') X ∧
  ∀M',dk_map_queue_update_or_push_result_any M M' v candidate→
    map_queue_exact_unvisited_dist g vs values M' ∧ dijkstra_dk_map_edge_phase_state g src u d (Znth e nv 0) hv tv wv nv vs values M'
end
end DijkstraDecreaseKey
