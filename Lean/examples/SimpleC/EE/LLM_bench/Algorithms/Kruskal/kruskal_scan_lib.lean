import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_correctness
import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_array_lib
namespace KruskalUnionFind
open AUXLib SumLib GraphLib GraphLib.undirected.tree MaxMinLib MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
set_option maxHeartbeats 2000000
noncomputable section

theorem scan_phase_from_greedy {g:G} {s:St} {chosen:Int} (he:KruskalEnv g)
    (hi:kruskal_greedy_invariant g s) (hc:chosen=KruskalUnionFind.graph_edge_count s.graph_in_state)
    (hn:0<KruskalUnionFind.graph_vertex_count g) : kruskal_scan_phase g s chosen := by
  obtain ⟨hno,hex,hvalid,hvertices⟩ := hi
  have hprog := forest_progress g s.graph_in_state he.1 hvalid hex hvertices
  obtain ⟨y,hm,hs⟩ := hex
  have hv := vertex_count_eq y g hm.1.2.2.subgraph_vertex
  have hsize := tree_distinct_size y hm.1.1 hm.1.2.1 (by omega)
  have hsub : valid_edges s.graph_in_state⊆valid_edges y := by
    intro e he
    exact List.mem_dedup.mpr (sub_evalid _ _ (g_valid1:=hvalid) hs.subgraph2_step_aux e (List.mem_dedup.mp he))
  have hle : KruskalUnionFind.graph_edge_count s.graph_in_state≤KruskalUnionFind.graph_edge_count y :=
    Int.ofNat_le.mpr (List.subperm_of_subset (List.nodup_dedup _) hsub).length_le
  have hnonnegative : 0≤KruskalUnionFind.graph_edge_count s.graph_in_state := Int.ofNat_zero_le _
  refine ⟨⟨by omega,by omega⟩,?_⟩
  simpa only [hc,state_selectable_edge] using hprog

theorem initial_scan {n m:Int} {f t w order:List Int} {g:G} (hn:2≤n)
    (hm:array_graph n m f t w g) (he:KruskalEnv g) :
    kruskal_scan_state g order 0 0 (KruskalUnionFind.initSt g) ∧
    union_find_connectivity_matches_state g (KruskalUnionFind.initSt g) (fun x => x) ∧
    output_prefix_matches_state g 0 [] [] [] (KruskalUnionFind.initSt g) := by
  have hi := greedy_init g he
  have hnv := array_vertex_count hm
  have hne := array_edge_count hm
  have hphase := scan_phase_from_greedy he hi (by rfl) (by omega)
  refine ⟨⟨⟨by omega,by have hh:=hm.2.2.2.1; omega⟩,hphase,rfl,?_,hi,?_⟩,?_,?_⟩
  · constructor
    · intro e he; exact (List.not_mem_nil he).elim
    · intro e u v he; exact (List.not_mem_nil he.1).elim
  · intro k hk; omega
  · intro u v hu hv
    constructor
    · intro h; change u=v at h; subst v; exact ⟨0,rfl⟩
    · intro hr
      rcases reachable_1n u v hr with ⟨z,⟨e,hs⟩,_⟩ | he
      · exact (List.not_mem_nil hs.1).elim
      · exact he
  · refine ⟨by omega,rfl,rfl,rfl,?_,?_⟩
    · intro i hi; omega
    · intro e he; exact (List.not_mem_nil he).elim

theorem scanned_prefix_extend {n m i chosen:Int} {ou ov ow eu ev ew order:List Int}
    {g:G} {s:St} {repr:Int → Int}
    (hm:array_graph n m ou ov ow g)
    (hs:after_sorted_edge_of_input m ou ov ow eu ev ew order) (hg:gvalid g)
    (hscan:kruskal_scan_state g order i chosen s)
    (hc:union_find_connectivity_matches_state g s repr)
    (he:repr (Znth i eu 0)=repr (Znth i ev 0)) (hi:0≤i ∧ i<m) :
    kruskal_scan_state g order (i+1) chosen s := by
  have hf := sorted_edge_facts hm hs hg hi
  have hnot : ¬state_selectable_edge g s (Znth i order (-1)) := by
    intro hsel
    exact hsel.2 _ _ hf.2.1 ((hc _ _ (step_vvalid1 g _ _ _ hf.2.1) (step_vvalid2 g _ _ _ hf.2.1)).mp he)
  refine ⟨⟨by omega,by have hh:=array_edge_count hm; omega⟩,hscan.2.1,hscan.2.2.1,hscan.2.2.2.1,hscan.2.2.2.2.1,?_⟩
  intro k hk
  by_cases heq:k=i
  · simpa only [heq] using hnot
  · exact hscan.2.2.2.2.2 k (by omega)

theorem exhausted_scan_complete {n m i chosen:Int} {ou ov ow eu ev ew order:List Int} {g:G} {s:St}
    (hm:array_graph n m ou ov ow g)
    (hs:after_sorted_edge_of_input m ou ov ow eu ev ew order)
    (hscan:kruskal_scan_state g order i chosen s) (hi:m≤i) : chosen=n-1 := by
  have hv:=array_vertex_count hm
  have hlen:=hs.1.2.2.2.2.2.2.1
  have hp:=hs.1.2.2.2.2.2.2.2.1
  have hn : ¬∃e,state_selectable_edge g s e := by
    rintro ⟨e,he⟩
    have hin : e∈Zrange 0 m := by have hh:=he.1; change e∈g.graph_edges at hh; rwa [hm.2.1] at hh
    obtain ⟨j,hj,hje⟩ := mem_Znth_index order e (-1) (hp.mem_iff.mpr hin)
    exact hscan.2.2.2.2.2 j (by omega) (hje.symm ▸ he)
  have hh : ¬chosen<KruskalUnionFind.graph_vertex_count g-1 := fun hc => hn (hscan.2.1.2.mpr hc)
  have hb:=hscan.2.1.1.2
  omega

theorem complete_program_return {g:G} {s:St} {chosen:Int}
    (hp:kruskal_scan_phase g s chosen) (hc:chosen=KruskalUnionFind.graph_vertex_count g-1) :
    KruskalProg g s () s := by
  apply (while_unfold _ _ s () s).mpr
  right
  refine ⟨(),s,⟨?_,rfl⟩,rfl,rfl⟩
  intro he
  have hh:=hp.2.mp he
  omega

theorem safe_complete_return {g:G} {s:St} {chosen:Int} {X:Unit → St → Prop}
    (hp:kruskal_scan_phase g s chosen) (hc:chosen=KruskalUnionFind.graph_vertex_count g-1)
    (hs:safeExec (kruskal_state_is s) (KruskalProg g) X) :
    safeExec (kruskal_state_is s) (ret ()) X := by
  obtain ⟨s0,hs0,hsafe⟩ := hs
  change s0=s at hs0
  subst s0
  refine ⟨s,rfl,?_⟩
  intro r t hr
  obtain ⟨rfl,rfl⟩ := hr
  exact hsafe () s (complete_program_return hp hc)
end
end KruskalUnionFind
