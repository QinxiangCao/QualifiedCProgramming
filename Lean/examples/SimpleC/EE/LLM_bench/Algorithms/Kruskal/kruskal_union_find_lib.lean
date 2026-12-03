import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_mst_lib
import SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib
import GraphLib.examples.kruskal
import SimpleC.EE.LLM_bench.Data_structures.union_find.union_find_adt_lib
namespace KruskalUnionFind
open AUXLib GraphLib GraphLib.undirected.tree MaxMinLib MonadLib.StateRelMonad SumLib
open scoped MonadLib.MonadNotation
noncomputable section
export UnionFindADT (UF)
export SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
  (G V E P St edge_src edge_dst edge_endpoints_valid graph_step graph_wf array_graph)
abbrev valid_vertices (g:G):List V:=g.graph_vertices.dedup
abbrev valid_edges (g:G):List E:=g.graph_edges.dedup
def graph_vertex_count (g:G):Int:=Zlength (valid_vertices g)
def graph_edge_count (g:G):Int:=Zlength (valid_edges g)
def initial_forest (g:G):G:=⟨g.graph_from,g.graph_to,g.graph_weight,g.graph_vertices,[]⟩
def initSt (g:G):St:=⟨initial_forest g⟩
def initStPred (g:G):St → Prop:=fun s=>s=initSt g
structure KruskalEnv (g:G):Prop where
  kruskal_graph_valid:gvalid g
  kruskal_connected:connected g

def graph_selectable_edge (g h:G) (e:E):Prop:=evalid g e ∧ ∀u v,step_aux g e u v → ¬reachable h u v
def forest_has_no_cycle (h:G):Prop:=∀u,¬∃p,is_simple_epath (P:=P) h u p u ∧ p≠[]
def forest_has_mst_extension (g h:G):Prop:=∃y,is_mst (P:=P) g y ∧ subgraph2 h y

def state_selectable_edge (g:G) (s:St) (e:E):Prop:=graph_selectable_edge g s.graph_in_state e
def add_to_mst (u v:V) (e:E):program St Unit:=update (fun s t=>addEdge s.graph_in_state t.graph_in_state u v e)
def Kruskal_body (g:G):program St Unit:=
  e <- get (fun s e=>min_object_of_subset Z_op_le (state_selectable_edge g s) (weight g) e) ;;
  uv <- get (fun (_:St) (uv:V×V)=>step_aux g e uv.1 uv.2) ;;
  add_to_mst uv.1 uv.2 e
def KruskalProg (g:G):program St Unit:=whileP (fun s=>∃e,state_selectable_edge g s e) (Kruskal_body g)
def kruskal_state_is (s0:St):St → Prop:=fun s=>s=s0
def kruskal_state_graph_matches (rg:G):St → Prop:=fun s=>s.graph_in_state=rg
def return_is_mst (g rg:G):Prop:=is_mst (P:=P) g rg

def growing_subgraph_steps (g:G) (s:St):Prop:=∀e u v,step_aux s.graph_in_state e u v → step_aux g e u v
def growing_subgraph_of (g:G) (s:St):Prop:=(∀e,evalid s.graph_in_state e → e∈g.graph_edges) ∧ growing_subgraph_steps g s
def selected_edge_is_min_edge (g:G) (order:List E) (i:Int) (s:St) (e:E):Prop:=
  e=Znth i order (-1) ∧ state_selectable_edge g s e ∧ min_object_of_subset Z_op_le (state_selectable_edge g s) (weight g) e
def selected_edge_pair (g:G) (e:E) (u v:V):Prop:=step_aux g e u v
def selected_edge_add_to_mst (s t:St) (u v:V) (e:E):Prop:=addEdge s.graph_in_state t.graph_in_state u v e

def edge_arrays_ordered_by (m:Int) (ou ov ow eu ev ew order:List Int):Prop:=
  Zlength ou=m ∧ Zlength ov=m ∧ Zlength ow=m ∧ Zlength eu=m ∧ Zlength ev=m ∧ Zlength ew=m ∧ Zlength order=m ∧
  List.Perm order (Zrange 0 m) ∧ ∀i,0≤i ∧ i<m → 
    let e:=Znth i order (-1)
    (0≤e ∧ e<m) ∧ Znth i eu 0=Znth e ou 0 ∧ Znth i ev 0=Znth e ov 0 ∧ Znth i ew 0=Znth e ow 0

def edge_arrays_sorted_by_weight (ew order:List Int):Prop:=∀i j,0≤i ∧ i<j → j<Zlength order → Znth i ew 0≤Znth j ew 0
def after_sorted_edge_of_input (m:Int) (ou ov ow eu ev ew order:List Int):Prop:=
  edge_arrays_ordered_by m ou ov ow eu ev ew order ∧ edge_arrays_sorted_by_weight ew order
def same_outside_edge_arrays_range (eu ev ew order eu' ev' ew' order':List Int) (left right:Int):Prop:=
  ∀i,0≤i → (i<left ∨ right<i) → Znth i eu 0=Znth i eu' 0 ∧ Znth i ev 0=Znth i ev' 0 ∧ Znth i ew 0=Znth i ew' 0 ∧ Znth i order (-1)=Znth i order' (-1)
def edge_arrays_partitioned_by_weight_at (ew:List Int) (left right pivot:Int):Prop:=
  (left≤pivot ∧ pivot≤right) ∧ (∀i,left≤i ∧ i<pivot → Znth i ew 0<Znth pivot ew 0) ∧ ∀i,pivot<i ∧ i≤right → Znth pivot ew 0≤Znth i ew 0
def edge_arrays_range_sorted_by_weight (ew:List Int) (left right:Int):Prop:=∀i j,left≤i ∧ i<j → j≤right → Znth i ew 0≤Znth j ew 0

def uf_domain (n x:Int):Prop:=0≤x ∧ x<n
def uf_initial (n:Int) (repr:Int → Int):Prop:=∀x,uf_domain n x → repr x=x
def uf_same_class (repr:Int → Int) (x y:Int):Prop:=repr x=repr y
def uf_different_class (repr:Int → Int) (x y:Int):Prop:=repr x≠repr y
def uf_merge (n:Int) (repr:Int → Int) (x y:Int) (repr':Int → Int):Prop:=
  uf_domain n x ∧ uf_domain n y ∧ SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib.merge (uf_domain n) repr x y repr'

def output_edge_at (g:G) (s:St) (ou ov ow:List Int) (i:Int):Prop:=∃e,evalid s.graph_in_state e ∧ step_aux s.graph_in_state e (Znth i ou 0) (Znth i ov 0) ∧ weight g e=some (Znth i ow 0)
def output_prefix_matches_state (g:G) (chosen:Int) (ou ov ow:List Int) (s:St):Prop:=
  0≤chosen ∧ Zlength ou=chosen ∧ Zlength ov=chosen ∧ Zlength ow=chosen ∧
  (∀i,0≤i ∧ i<chosen → output_edge_at g s ou ov ow i) ∧
  ∀e,evalid s.graph_in_state e → ∃i,(0≤i ∧ i<chosen) ∧ step_aux s.graph_in_state e (Znth i ou 0) (Znth i ov 0) ∧ weight g e=some (Znth i ow 0)
def kruskal_result_graph_matches_array (ru rv rw:List Int) (g rg:G):Prop:=
  0≤graph_vertex_count g ∧ Zlength ru=graph_vertex_count g-1 ∧ Zlength rv=graph_vertex_count g-1 ∧ Zlength rw=graph_vertex_count g-1 ∧
  (∀i,i∈Zrange 0 (graph_vertex_count g-1) → ∃e,evalid rg e ∧ step_aux rg e (Znth i ru 0) (Znth i rv 0) ∧ weight g e=some (Znth i rw 0)) ∧
  ∀e,evalid rg e → ∃i,i∈Zrange 0 (graph_vertex_count g-1) ∧ step_aux rg e (Znth i ru 0) (Znth i rv 0) ∧ weight g e=some (Znth i rw 0)
def union_find_connectivity_matches_state (g:G) (s:St) (repr:Int → Int):Prop:=
  ∀u v,u∈g.graph_vertices → v∈g.graph_vertices → (repr u=repr v↔reachable s.graph_in_state u v)
def scanned_prefix_not_selectable (g:G) (order:List E) (i:Int) (s:St):Prop:=∀k,0≤k ∧ k<i → ¬state_selectable_edge g s (Znth k order (-1))
def kruskal_scan_phase (g:G) (s:St) (chosen:Int):Prop:=
  (0≤chosen ∧ chosen≤graph_vertex_count g-1) ∧ ((∃e,state_selectable_edge g s e)↔chosen<graph_vertex_count g-1)
def kruskal_greedy_invariant (g:G) (s:St):Prop:=forest_has_no_cycle s.graph_in_state ∧ forest_has_mst_extension g s.graph_in_state ∧ gvalid s.graph_in_state ∧ subgraph_vertex_eq s.graph_in_state g
def kruskal_scan_state (g:G) (order:List E) (i chosen:Int) (s:St):Prop:=
  (0≤i ∧ i≤graph_edge_count g) ∧ kruskal_scan_phase g s chosen ∧ chosen=graph_edge_count s.graph_in_state ∧ growing_subgraph_of g s ∧ kruskal_greedy_invariant g s ∧ scanned_prefix_not_selectable g order i s
end
end KruskalUnionFind
