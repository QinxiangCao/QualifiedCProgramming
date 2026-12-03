import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.concrete_graphs
import MonadLib.StateRelMonad.safeexec_lib
import MonadLib.StateRelMonad.FixpointLib
namespace DijkstraLinkedForwardStar
export DijkstraGraph (G)
noncomputable section
open AUXLib GraphLib DijkstraGraph MaxMinLib
set_option maxHeartbeats 800000
structure state where
  visited : Int→Prop
  dist : Int→Option Int
abbrev visited:=state.visited
abbrev dist:=state.dist
def initial_state (src:Int):state:=⟨fun _=>False,fun v=>if v=src then some 0 else none⟩
def nonnegative_edges (g:G):Prop:=∀e:E,Z_op_le (some 0) (weight g e)
def shortest_path_relaxation_bounded (g:G) (src bound:Int):Prop:=
  ∀u v e du w,vvalid g u→vvalid g v→step_aux g e u v→
    min_value_weight_epath (P:=PathData) g src u (some du)→weight g e=some w→0≤du+w ∧ du+w<bound
def storage_index (i:Int):Prop:=0≤i ∧ i<DijkstraGraph.max_vertices
def max_priority_queue_size:Int:=200005
def edge_index (count i:Int):Prop:=0≤i ∧ i<count
def dist_cell (values:List Int) (v:Int):Int:=Znth v values DijkstraGraph.infinity
abbrev distance_as_cell:=DijkstraGraph.distance_as_cell
abbrev cell_as_distance:=DijkstraGraph.cell_as_distance
def vector_shape (values:List Int):Prop:=Zlength values=DijkstraGraph.max_vertices
def dist_values_safe (values:List Int):Prop:=∀v,storage_index v→0≤dist_cell values v ∧ dist_cell values v≤DijkstraGraph.infinity
def dist_init_loop (i:Int) (values:List Int):Prop:=vector_shape values ∧ (0≤i ∧ i≤DijkstraGraph.max_vertices) ∧ ∀v,storage_index v→v<i→dist_cell values v=DijkstraGraph.infinity
def graph_has_size (g:G) (n:Int):Prop:=g.vertex_count=n ∧ 0≤n ∧ n≤DijkstraGraph.max_vertices
abbrev vertex_valid:=DijkstraGraph.vertex_valid
inductive next_chain (next_values:List Int):Int→Int→Prop
| here (e:Int):0≤e ∧ e<Zlength next_values→next_chain next_values e e
| next (cur e:Int):0≤cur ∧ cur<Zlength next_values→Znth cur next_values (-1)≠ -1→
    next_chain next_values (Znth cur next_values (-1)) e→next_chain next_values cur e
def forward_star_edge (head_values to_values weight_values next_values:List Int) (u v w:Int):Prop:=
  storage_index u ∧ ∃e,next_chain next_values (Znth u head_values (-1)) e ∧
    (0≤e ∧ e<Zlength to_values) ∧ Znth e to_values 0=v ∧ Znth e weight_values 0=w
def edge_values_safe (vertex_count edge_count:Int) (to_values weight_values next_values:List Int):Prop:=
  Zlength to_values=edge_count ∧ Zlength weight_values=edge_count ∧ Zlength next_values=edge_count ∧
  ∀e,edge_index edge_count e→(0≤Znth e to_values 0 ∧ Znth e to_values 0<vertex_count) ∧
    storage_index (Znth e to_values 0) ∧ (0≤Znth e weight_values 0 ∧ Znth e weight_values 0≤DijkstraGraph.infinity) ∧
    (Znth e next_values (-1)= -1 ∨ edge_index edge_count (Znth e next_values (-1)))
def head_values_safe (vertex_count edge_count:Int) (head_values:List Int):Prop:=
  Zlength head_values=vertex_count ∧ ∀u,0≤u ∧ u<vertex_count→
    Znth u head_values (-1)= -1 ∨ edge_index edge_count (Znth u head_values (-1))
def forward_star_chain_wf (head_values to_values next_values:List Int):Prop:=
  (∀e,0≤e ∧ e<Zlength next_values→Znth e next_values (-1)≠ -1→¬next_chain next_values (Znth e next_values (-1)) e) ∧
  (∀u i j,storage_index u→next_chain next_values (Znth u head_values (-1)) i→
    next_chain next_values (Znth u head_values (-1)) j→0≤i ∧ i<Zlength to_values→
    0≤j ∧ j<Zlength to_values→Znth i to_values 0=Znth j to_values 0→i=j) ∧
  ∀u e,storage_index u→Znth u head_values (-1)≠ -1→next_chain next_values (Znth u head_values (-1)) e→0≤e ∧ e<Zlength next_values
def forward_star_model (g:G) (edge_count:Int) (head_values to_values weight_values next_values:List Int):Prop:=
  DijkstraGraph.graph_wf g ∧ graph_has_size g (Zlength head_values) ∧ (0≤edge_count ∧ edge_count≤max_priority_queue_size) ∧
  head_values_safe g.vertex_count edge_count head_values ∧ edge_values_safe g.vertex_count edge_count to_values weight_values next_values ∧
  (∀u v w,vertex_valid g u→vertex_valid g v→(g.edge_weight u v=some w↔forward_star_edge head_values to_values weight_values next_values u v w)) ∧
  (∀u v w1 w2,forward_star_edge head_values to_values weight_values next_values u v w1→
    forward_star_edge head_values to_values weight_values next_values u v w2→w1=w2) ∧
  forward_star_chain_wf head_values to_values next_values
namespace GraphForwardStar
open SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
noncomputable def store_graph (g:G) (edge_count head to_addr weight next:Int):Assertion:=
  EX hv:List Int, EX tv:List Int, EX wv:List Int, EX nv:List Int,
  “ forward_star_model g edge_count hv tv wv nv ” &&
  (naive_C_Rules.IntArray.full head g.vertex_count hv **
   (naive_C_Rules.IntArray.full to_addr edge_count tv **
    (naive_C_Rules.IntArray.full weight edge_count wv ** naive_C_Rules.IntArray.full next edge_count nv)))
end GraphForwardStar
def graph_dist_model (g:G) (values:List Int) (s:state):Prop:=
  vector_shape values ∧ dist_values_safe values ∧ ∀v,vertex_valid g v→dist_cell values v=distance_as_cell (s.dist v)
def visited_set_empty (vs:Int→Prop):Prop:=∀v,¬vs v
def visited_set_add (vs:Int→Prop) (u:Int) (vs':Int→Prop):Prop:=∀v,vs' v↔vs v ∨ v=u
def visited_set_valid (g:G) (vs:Int→Prop):Prop:=∀v,vs v→vertex_valid g v
def graph_state_invalid_default (g:G) (s:state):Prop:=∀v,¬vertex_valid g v→s.dist v=none ∧ ¬s.visited v
def graph_state_model (g:G) (vs:Int→Prop) (values:List Int) (s:state):Prop:=
  graph_dist_model g values s ∧ (∀v,vertex_valid g v→(vs v↔s.visited v)) ∧ graph_state_invalid_default g s
def set_state_visited (u:Int) (s:state):state:={s with visited:=fun v=>s.visited v ∨ v=u}
def dijkstra_init_dist (n src:Int) (values:List Int):Prop:=
  vector_shape values ∧ dist_values_safe values ∧ (0<n ∧ n≤DijkstraGraph.max_vertices) ∧
  (0≤src ∧ src<n) ∧ ∀v,0≤v ∧ v<n→dist_cell values v=if v=src then 0 else DijkstraGraph.infinity
def initial_dist_values (src:Int):List Int:=replace_Znth src 0 (List.replicate DijkstraGraph.max_vertices.toNat DijkstraGraph.infinity)
def dijkstra_distance_correct (g:G) (src:Int) (s:state):Prop:=
  ∀v,reachable g src v→min_value_weight_epath (P:=PathData) g src v (s.dist v)
def dijkstra_shortest_dist (g:G) (src:Int) (values:List Int):Prop:=∃s,graph_dist_model g values s ∧ dijkstra_distance_correct g src s
def state_distance_cell (v:Int) (s:state):Int:=distance_as_cell (s.dist v)
def set_state_distance (v distance:Int) (s:state):state:={s with dist:=fun u=>if u=v then cell_as_distance distance else s.dist u}
noncomputable def dijkstra_array_state (g:G) (vs:Int→Prop) (values:List Int):state:=by
  classical
  exact ⟨fun v=>vertex_valid g v ∧ vs v,fun v=>if vertex_valid g v then cell_as_distance (dist_cell values v) else none⟩
def dijkstra_visited_dist_final (g:G) (src:Int) (s:state):Prop:=
  ∀v,s.visited v→min_value_weight_epath (P:=PathData) g src v (s.dist v) ∧
    min_value_weight_epath_in_vset (P:=PathData) g src v s.visited (s.dist v)
def dijkstra_unvisited_dist_optimal (g:G) (src:Int) (s:state):Prop:=
  ∀v,¬s.visited v→min_value_weight_epath_in_vset (P:=PathData) g src v s.visited (s.dist v)
def dijkstra_visited_le_unvisited (s:state):Prop:=∀u v,s.visited u→¬s.visited v→Z_op_le (s.dist u) (s.dist v)
def dijkstra_first_step_invariant (g:G) (src:Int) (done:E→Prop) (s:state):Prop:=
  (∀v,s.visited v↔v=src) ∧ s.dist src=some 0 ∧
  (∀v e,v≠src→done e→step_aux g e src v→s.dist v=weight g e) ∧
  ∀v,v≠src→(∀e,done e→¬step_aux g e src v)→s.dist v=none
def dijkstra_relax_step_invariant (g:G) (u:Int) (s0:state) (done:E→Prop) (s:state):Prop:=
  (∀v,s.visited v↔s0.visited v) ∧ s.dist u=s0.dist u ∧
  (∀v e,v≠u→done e→step_aux g e u v→s.dist v=Z_op_min (s0.dist v) (Z_op_plus (s0.dist u) (weight g e))) ∧
  ∀v,v≠u→(∀e,done e→¬step_aux g e u v)→s.dist v=s0.dist v
def dijkstra_math_invariant (g:G) (src:Int) (vs:Int→Prop) (values:List Int):Prop:=
  dijkstra_visited_dist_final g src (dijkstra_array_state g vs values) ∧
  dijkstra_unvisited_dist_optimal g src (dijkstra_array_state g vs values) ∧
  dijkstra_visited_le_unvisited (dijkstra_array_state g vs values)
def dijkstra_selected_min (g:G) (vs:Int→Prop) (values:List Int) (u:Int):Prop:=
  min_object_of_subset Z_op_le (fun v=>¬(dijkstra_array_state g vs values).visited v)
    (dijkstra_array_state g vs values).dist u
def dijkstra_after_visit_state (g:G) (vs:Int→Prop) (values:List Int) (u:Int):state:=
  set_state_visited u (dijkstra_array_state g vs values)
def dijkstra_edge_math_state (g:G) (src:Int) (before after:Int→Prop) (u:Int) (base:List Int) (done:E→Prop) (values:List Int):Prop:=
  visited_set_add before u after ∧ dijkstra_math_invariant g src before base ∧
  dijkstra_selected_min g before base u ∧
  dijkstra_relax_step_invariant g u (dijkstra_after_visit_state g before base u) done (dijkstra_array_state g after values)
def forward_star_outgoing_edge_set (hv tv wv nv:List Int) (u:Int) (e:E):Prop:=
  ∃v w,e=(u,v) ∧ forward_star_edge hv tv wv nv u v w
def forward_star_suffix_index (nv:List Int) (edge idx:Int):Prop:=edge≠ -1 ∧ next_chain nv edge idx
def forward_star_suffix_edge_set (tv wv nv:List Int) (u edge:Int) (e:E):Prop:=
  ∃idx v w,forward_star_suffix_index nv edge idx ∧ e=(u,v) ∧ (0≤idx ∧ idx<Zlength tv) ∧ Znth idx tv 0=v ∧ Znth idx wv 0=w
def forward_star_done_edge_set (hv tv wv nv:List Int) (u edge:Int) (e:E):Prop:=
  forward_star_outgoing_edge_set hv tv wv nv u e ∧ ¬forward_star_suffix_edge_set tv wv nv u edge e
def source_visited_set (src:Int):Int→Prop:=fun v=>v=src
def dijkstra_first_step_math_state (g:G) (src:Int) (done:E→Prop) (values:List Int):Prop:=
  dijkstra_first_step_invariant g src done (dijkstra_array_state g (source_visited_set src) values)
end
end DijkstraLinkedForwardStar
