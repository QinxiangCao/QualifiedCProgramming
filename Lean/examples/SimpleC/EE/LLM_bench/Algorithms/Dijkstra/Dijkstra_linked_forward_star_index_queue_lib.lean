import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_common_lib
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib
namespace DijkstraIndexQueue
open AUXLib DijkstraLinkedForwardStar MonadLib.StateRelMonad
open DijkstraGraph (infinity graph_wf)
open MonadLib (CntOrBrk)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib
open scoped MonadLib.MonadNotation
noncomputable section
abbrev Queue:=multiset (Int×Int)
def index_queue_push_result (before after:Queue) (v d:Int):Prop:=after=multiset_insert before (heap_item d v)
def index_queue_pop_result (before after:Queue) (v d:Int):Prop:=
  ∃popped,popped=heap_item d v ∧ multiset_minimum before popped ∧ after=multiset_remove before popped

def heap_queue_items_valid (g:G) (q:Queue):Prop:=
  ∀item,item∈mlist q→vertex_valid g (item_data item) ∧ 0≤item_key item ∧ item_key item≤infinity

def heap_queue_refines_unvisited_dist (g:G) (vs:Int→Prop) (values:List Int) (q:Queue):Prop:=
  (∀v,vertex_valid g v→¬vs v→dist_cell values v<infinity→(dist_cell values v,v)∈mlist q) ∧
  (∀d v,(d,v)∈mlist q→d=dist_cell values v→¬vs v) ∧
  (∀d v,(d,v)∈mlist q→dist_cell values v≤d) ∧
  (∀d v,(d,v)∈mlist q→d<infinity) ∧ (mlist q).Nodup

def vertex_pair_valid (g:G) (p:Int×Int):Prop:=vertex_valid g p.1 ∧ vertex_valid g p.2
def vertex_pair_code (p:Int×Int):Int:=p.1*DijkstraGraph.max_vertices+p.2
def processed_vertex_pair_budget (g:G) (pairs:List (Int×Int)) (q:Queue):Prop:=
  pairs.Nodup ∧ (∀p∈pairs,vertex_pair_valid g p) ∧ multiset_size q≤Zlength pairs+1

def processed_vertex_pairs_from_visited (vs:Int→Prop) (pairs:List (Int×Int)):Prop:=∀u v,(u,v)∈pairs→vs u
def forward_star_pair_suffix_fresh (u:Int) (tv nv:List Int) (e:Int) (pairs:List (Int×Int)):Prop:=
  ∀idx,next_chain nv e idx→(u,Znth idx tv 0)∉pairs

def heap_queue_loop_capacity_state (g:G) (vs:Int→Prop) (q:Queue):Prop:=
  ∃pairs,processed_vertex_pair_budget g pairs q ∧ processed_vertex_pairs_from_visited vs pairs

def heap_queue_edge_capacity_state (g:G) (vs:Int→Prop) (u e:Int) (hv tv nv:List Int) (q:Queue):Prop:=
  vs u ∧ (e= -1 ∨ next_chain nv (Znth u hv (-1)) e) ∧
    ∃pairs,processed_vertex_pair_budget g pairs q ∧ processed_vertex_pairs_from_visited vs pairs ∧ forward_star_pair_suffix_fresh u tv nv e pairs

def dijkstra_heap_loop_state (g:G) (src:Int) (_vs:Int→Prop) (values:List Int) (q:Queue):Prop:=
  graph_wf g ∧ vertex_valid g src ∧ nonnegative_edges g ∧ vector_shape values ∧ dist_values_safe values ∧ heap_queue_items_valid g q

def dijkstra_heap_edge_loop_state (g:G) (src:Int) (vs:Int→Prop) (u d e:Int) (values:List Int) (q:Queue):Prop:=
  dijkstra_heap_loop_state g src vs values q ∧ vertex_valid g u ∧ dist_cell values u=d ∧ -1≤e

def index_queue_pop_choice (q:Queue):program state ((Queue×Int)×Int):=get (fun _ r=>index_queue_pop_result q r.1.1 r.1.2 r.2)
def index_queue_push_choice (q:Queue) (v d:Int):program state Queue:=get (fun _ q'=>index_queue_push_result q q' v d)
def dijkstra_heap_lfs_edge_body (_hv tv wv nv:List Int) (_u d:Int) (acc:Int×Queue):program state (CntOrBrk (Int×Queue) Queue):=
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
          M' <- index_queue_push_choice M v candidate ;;
          ret (.by_continue (next,M')))
        (test (fun s=>w<0 ∨ d>infinity-w ∨ candidate≥state_distance_cell v s) ;;
          ret (.by_continue (next,M))))
def dijkstra_heap_lfs_edge_loop (hv tv wv nv:List Int) (u d e:Int) (M:Queue):program state Queue:=
  repeat_break (dijkstra_heap_lfs_edge_body hv tv wv nv u d) (e,M)

def dijkstra_heap_lfs_loop_body (hv tv wv nv:List Int) (q:Queue):program state (CntOrBrk Queue Unit):=
  choice (test (fun _=>mlist q=[]) ;; ret (.by_break ()))
    (test (fun _=>mlist q≠[]) ;;
      r <- index_queue_pop_choice q ;;
      choice (test (fun s=>r.2=state_distance_cell r.1.2 s) ;;
        update' (set_state_visited r.1.2) ;;
        q' <- dijkstra_heap_lfs_edge_loop hv tv wv nv r.1.2 r.2 (Znth r.1.2 hv 0) r.1.1 ;;
        ret (.by_continue q'))
        (test (fun s=>r.2≠state_distance_cell r.1.2 s) ;; ret (.by_continue r.1.1)))
def dijkstra_heap_lfs_loop (hv tv wv nv:List Int) (q:Queue):program state Unit:=repeat_break (dijkstra_heap_lfs_loop_body hv tv wv nv) q
def singleton_source_queue (src:Int):Queue:=multiset_insert (list_to_multiset []) (heap_item 0 src)
def dijkstra_heap_lfs_program (src:Int) (hv tv wv nv:List Int):program state Unit:=dijkstra_heap_lfs_loop hv tv wv nv (singleton_source_queue src)
def dijkstra_heap_lfs_edge_loop_cont (hv tv wv nv:List Int) (u d e:Int) (q:Queue):program state Unit:=
  q' <- dijkstra_heap_lfs_edge_loop hv tv wv nv u d e q ;; dijkstra_heap_lfs_loop hv tv wv nv q'
def dijkstra_heap_lfs_after_pop_cont (hv tv wv nv:List Int) (q:Queue) (u d:Int):program state Unit:=
  choice (test (fun s=>d=state_distance_cell u s) ;; update' (set_state_visited u) ;; dijkstra_heap_lfs_edge_loop_cont hv tv wv nv u d (Znth u hv 0) q)
    (test (fun s=>d≠state_distance_cell u s) ;; dijkstra_heap_lfs_loop hv tv wv nv q)
def dijkstra_heap_loop_phase_state (g:G) (src:Int) (vs:Int→Prop) (values:List Int) (q:Queue):Prop:=
  (visited_set_empty vs ∧ dijkstra_init_dist g.vertex_count src values ∧ shortest_path_relaxation_bounded g src infinity ∧ q=singleton_source_queue src) ∨
  (visited_set_valid g vs ∧ shortest_path_relaxation_bounded g src infinity ∧ dijkstra_math_invariant g src vs values)
def dijkstra_heap_edge_phase_state (g:G) (src u d e:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (_M:Queue):Prop:=
  (0≤d ∧ d<infinity) ∧
  (((∀v,vs v↔v=src) ∧ shortest_path_relaxation_bounded g src infinity ∧ u=src ∧ d=0 ∧
    (e= -1 ∨ next_chain nv (Znth src hv (-1)) e) ∧
    dijkstra_first_step_math_state g src (forward_star_done_edge_set hv tv wv nv src e) values) ∨
   (∃before base,visited_set_valid g before ∧ shortest_path_relaxation_bounded g src infinity ∧
    visited_set_add before u vs ∧ d=dist_cell base u ∧ (e= -1 ∨ next_chain nv (Znth u hv (-1)) e) ∧
    dijkstra_edge_math_state g src before vs u base (forward_star_done_edge_set hv tv wv nv u e) values))

def dijkstra_heap_loop_refines (g:G) (src:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (q:Queue) (X:Unit→state→Prop):Prop:=
  safeExec (graph_state_model g vs values) (dijkstra_heap_lfs_loop hv tv wv nv q) X ∧ heap_queue_loop_capacity_state g vs q ∧
    heap_queue_refines_unvisited_dist g vs values q ∧ dijkstra_heap_loop_phase_state g src vs values q

def dijkstra_heap_after_pop_refines (g:G) (src:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (q:Queue) (u d:Int) (X:Unit→state→Prop):Prop:=
  safeExec (graph_state_model g vs values) (dijkstra_heap_lfs_after_pop_cont hv tv wv nv q u d) X ∧ heap_queue_loop_capacity_state g vs q ∧
    ∃before,dijkstra_heap_loop_state g src vs values before ∧ heap_queue_refines_unvisited_dist g vs values before ∧ index_queue_pop_result before q u d ∧ dijkstra_heap_loop_phase_state g src vs values before

def dijkstra_heap_edge_loop_refines (g:G) (src u d e:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (q:Queue) (X:Unit→state→Prop):Prop:=
  safeExec (graph_state_model g vs values) (dijkstra_heap_lfs_edge_loop_cont hv tv wv nv u d e q) X ∧ heap_queue_edge_capacity_state g vs u e hv tv nv q ∧
    heap_queue_refines_unvisited_dist g vs values q ∧ dijkstra_heap_edge_phase_state g src u d e hv tv wv nv vs values q

def dijkstra_heap_lfs_initial_refines (g:G) (src:Int) (hv tv wv nv:List Int) (X:Unit→state→Prop):Prop:=
  safeExec (fun s=>s=initial_state src) (dijkstra_heap_lfs_program src hv tv wv nv) X ∧ shortest_path_relaxation_bounded g src infinity

def dijkstra_heap_after_relax_refines (g:G) (src u d e v c:Int) (hv tv wv nv:List Int) (vs:Int→Prop) (values:List Int) (q:Queue) (X:Unit→state→Prop):Prop:=
  safeExec (graph_state_model g vs values) (q' <- index_queue_push_choice q v c ;; dijkstra_heap_lfs_edge_loop_cont hv tv wv nv u d (Znth e nv 0) q') X ∧
  heap_queue_edge_capacity_state g vs u e hv tv nv q ∧
  ∀q',index_queue_push_result q q' v c→heap_queue_refines_unvisited_dist g vs values q' ∧ dijkstra_heap_edge_phase_state g src u d (Znth e nv 0) hv tv wv nv vs values q'
end
end DijkstraIndexQueue
