import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_lib
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
open AUXLib SumLib GraphLib MaxMinLib MonadLib.StateRelMonad

noncomputable abbrev selected_edges_match_state := parent_edges_match_state
def partial_map_empty : partial_map := fun _ => none

def prim_queue_map_initial (before after : partial_map) (vertex key : Int) : Prop :=
  before = partial_map_empty ∧ after = partial_map_add before vertex key

def prim_queue_map_pop (before after : partial_map) (vertex key : Int) : Prop :=
  partial_map_minimum before (heap_item key vertex) ∧ after = partial_map_remove before vertex

def prim_queue_map_update_or_push (before after : partial_map)
    (size_before size_after vertex key : Int) : Prop :=
  partial_map_update_or_add_size before size_before size_after vertex key ∧
  after = partial_map_update_or_add before vertex key

noncomputable def prim_heap_map_matches_state (g : G) (s : St)
    (lowcost edge_parent : List Int) (inf : Int) (M : partial_map) : Prop :=
  (∀ vertex key, partial_map_present M vertex key →
    candidate_vertex g s lowcost edge_parent inf vertex ∧ key = Znth vertex lowcost 0) ∧
  (∀ vertex, candidate_vertex g s lowcost edge_parent inf vertex →
    partial_map_present M vertex (Znth vertex lowcost 0))

noncomputable def candidate_vertex_by (g : G) (s : St) (edge_for_vertex : V → E → Prop)
    (lowcost edge_parent : List Int) (inf : Int) (v : V) : Prop :=
  v ∈ g.graph_vertices ∧ ¬ vvalid s.graph_in_state v ∧
  Znth v edge_parent 0 ≠ -1 ∧
  (0 ≤ Znth v edge_parent 0 ∧ Znth v edge_parent 0 < 2 * graph_edge_count g) ∧
  Znth v lowcost 0 < inf ∧
  min_object_of_subset Z_op_le (edge_for_vertex v) (weight g) (Znth v edge_parent 0 / 2) ∧
  weight g (Znth v edge_parent 0 / 2) = some (Znth v lowcost 0)

noncomputable def prim_heap_map_matches_state_by (g : G) (s : St)
    (edge_for_vertex : V → E → Prop) (lowcost edge_parent : List Int) (inf : Int)
    (M : partial_map) : Prop :=
  (∀ vertex key, partial_map_present M vertex key →
    candidate_vertex_by g s edge_for_vertex lowcost edge_parent inf vertex ∧ key = Znth vertex lowcost 0) ∧
  (∀ vertex, candidate_vertex_by g s edge_for_vertex lowcost edge_parent inf vertex →
    partial_map_present M vertex (Znth vertex lowcost 0))

noncomputable def prim_heap_map_pop_selects_min_vertex (g : G) (s : St)
    (lowcost edge_parent : List Int) (inf : Int) (M : partial_map) (key vertex : Int) : Prop :=
  partial_map_minimum M (heap_item key vertex) ∧
  prim_heap_map_matches_state g s lowcost edge_parent inf M ∧
  key = Znth vertex lowcost 0 ∧
  min_vertex_in_range g s (Zlength lowcost) inf vertex lowcost edge_parent

noncomputable def partial_map_update_one_directed_edge (g : G) (s_next : St)
    (to_new wt_new lowcost_in : List Int) (de : DE) (M_in M_out : partial_map) : Prop :=
  let v := Znth de to_new 0
  let w := Znth de wt_new 0
  (is_cut_edge_to_vertex g s_next v (de / 2) ∧ w < Znth v lowcost_in 0 ∧
    M_out = partial_map_update_or_add M_in v w) ∨
  ((¬ is_cut_edge_to_vertex g s_next v (de / 2) ∨ Znth v lowcost_in 0 ≤ w) ∧ M_out = M_in)

inductive scan_directed_edges_partial_map_update (g : G) (s_next : St)
    (to_new wt_new : List Int) : List DE →
    List Int → List DE → partial_map → List Int → List DE → partial_map → Prop
  | nil (lc ep : List Int) (M : partial_map) :
      scan_directed_edges_partial_map_update g s_next to_new wt_new [] lc ep M lc ep M
  | cons (de : DE) (rest : List DE) (lc0 ep0 lc1 ep1 lc2 ep2 : List Int)
      (M0 M1 M2 : partial_map) :
      scan_one_directed_edge_update g s_next to_new wt_new lc0 ep0 de lc1 ep1 →
      partial_map_update_one_directed_edge g s_next to_new wt_new lc0 de M0 M1 →
      scan_directed_edges_partial_map_update g s_next to_new wt_new rest lc1 ep1 M1 lc2 ep2 M2 →
      scan_directed_edges_partial_map_update g s_next to_new wt_new (de::rest) lc0 ep0 M0 lc2 ep2 M2

noncomputable def add_vertex_directed_edges_for_vertex (g : G) (s_next : St)
    (from_new to_new : List DE) (minIndex : V) (edge_for_vertex : V → E → Prop)
    (v : V) (e : E) : Prop :=
  edge_for_vertex v e ∨ ∃ de, de ∈ vertex_directed_edges g from_new minIndex ∧
    v = Znth de to_new 0 ∧ e = de / 2 ∧ is_cut_edge_to_vertex g s_next v e

noncomputable def scan_minIndex_adjacency_map_prefix_update (g : G) (s_next : St)
    (from_new first link to_new wt_new : List Int) (minIndex : V) (current_e : DE)
    (lowcost_before edge_parent_before : List Int) (M_before : partial_map)
    (lowcost_current edge_parent_current : List Int) (M_current : partial_map) : Prop :=
  ∃ (edge_for_base : V → E → Prop) (scanned_edges remaining_edges : List DE),
    is_first_link_chain link first minIndex (scanned_edges ++ remaining_edges) ∧
    is_link_chain link current_e remaining_edges ∧
    List.Perm (scanned_edges ++ remaining_edges) (vertex_directed_edges g from_new minIndex) ∧
    scan_directed_edges_partial_map_update g s_next to_new wt_new scanned_edges
      lowcost_before edge_parent_before M_before lowcost_current edge_parent_current M_current ∧
    lowcost_parent_match_by g (fun v => ¬ vvalid s_next.graph_in_state v)
      (add_scanned_edges_for_vertex g s_next to_new edge_for_base scanned_edges)
      lowcost_current edge_parent_current 1000000000 ∧
    prim_heap_map_matches_state_by g s_next
      (add_scanned_edges_for_vertex g s_next to_new edge_for_base scanned_edges)
      lowcost_current edge_parent_current 1000000000 M_current ∧
    (∀ v e, ¬ vvalid s_next.graph_in_state v →
      (add_vertex_directed_edges_for_vertex g s_next from_new to_new minIndex edge_for_base v e ↔
       is_cut_edge_to_vertex g s_next v e))

noncomputable def scan_minIndex_adjacency_map_update (g : G) (s_next : St)
    (from_new first link to_new wt_new : List Int) (minIndex : V)
    (lowcost_before edge_parent_before : List Int) (M_before : partial_map)
    (lowcost_after edge_parent_after : List Int) (M_after : partial_map) : Prop :=
  scan_minIndex_adjacency_update g s_next from_new first link to_new wt_new minIndex
    lowcost_before edge_parent_before lowcost_after edge_parent_after ∧
  prim_heap_map_matches_state g s_next lowcost_after edge_parent_after 1000000000 M_after

noncomputable def prim_heap_loop_state (g : G) (src : V) (chosen : Int) (s : St)
    (lowcost visited edge_parent : List Int) (M : partial_map) (X : Unit → St → Prop) : Prop :=
  (chosen = 0 ∧ s = initSt g src ∧
   lowcost = replace_Znth src 0 (AUXLib.«repeat» 1000000000 (Zlength lowcost).toNat) ∧
   visited = AUXLib.«repeat» 0 (Zlength visited).toNat ∧
   edge_parent = AUXLib.«repeat» (-1) (Zlength edge_parent).toNat ∧
   M = partial_map_add partial_map_empty src 0 ∧ safeExec (initStPred g src) (Prim2 g) X) ∨
  (1 ≤ chosen ∧ growing_subgraph_state g s ∧ visited_matches_state g s visited ∧
   state_vertex_count s = chosen ∧ selected_edges_match_state g src s edge_parent ∧
   lowcost_parent_match g s lowcost edge_parent 1000000000 ∧
   prim_heap_map_matches_state g s lowcost edge_parent 1000000000 M ∧
   safeExec (prim_state_is s) (Prim2_loop g (chosen-1)) X)

noncomputable def prim_heap_after_pop_state (g : G) (src : V) (chosen : Int) (s : St)
    (lowcost visited edge_parent : List Int) (M_before M_after : partial_map)
    (minIndex minCost : Int) (X : Unit → St → Prop) : Prop :=
  prim_heap_loop_state g src chosen s lowcost visited edge_parent M_before X ∧
  prim_queue_map_pop M_before M_after minIndex minCost ∧
  ((chosen = 0 ∧ minIndex = src ∧ minCost = 0 ∧ s = initSt g src) ∨
   (1 ≤ chosen ∧ prim_heap_map_pop_selects_min_vertex g s lowcost edge_parent
    1000000000 M_before minCost minIndex))

noncomputable def prim_heap_scan_state (g : G) (src : V) (chosen : Int) (s_before s_after : St)
    (from_new first link to_new weight_new lowcost_before visited_after edge_parent_before
     lowcost_current edge_parent_current : List Int) (current_e minIndex minCost : Int)
    (M_before : partial_map) (lowcost_out edge_parent_out : List Int) (M_current : partial_map)
    (X : Unit → St → Prop) : Prop :=
  1 ≤ chosen ∧ growing_subgraph_state g s_after ∧ visited_matches_state g s_after visited_after ∧
  state_vertex_count s_after = chosen ∧ selected_edges_match_state g src s_after edge_parent_before ∧
  scan_minIndex_adjacency_map_prefix_update g s_after from_new first link to_new weight_new
    minIndex current_e lowcost_before edge_parent_before M_before lowcost_current edge_parent_current M_current ∧
  lowcost_out = lowcost_current ∧ edge_parent_out = edge_parent_current ∧
  safeExec (prim_state_is s_after) (Prim2_loop g (chosen-1)) X

noncomputable def prim_heap_done_state (g : G) (src : V) (s : St)
    (lowcost visited edge_parent : List Int) (M : partial_map) (X : Unit → St → Prop) : Prop :=
  growing_subgraph_state g s ∧ visited_matches_state g s visited ∧
  state_vertex_count s = Zlength lowcost ∧ selected_edges_match_state g src s edge_parent ∧
  lowcost_parent_match g s lowcost edge_parent 1000000000 ∧
  prim_heap_map_matches_state g s lowcost edge_parent 1000000000 M ∧
  safeExec (prim_state_is s) (MonadLib.StateRelMonad.ret ()) X

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
