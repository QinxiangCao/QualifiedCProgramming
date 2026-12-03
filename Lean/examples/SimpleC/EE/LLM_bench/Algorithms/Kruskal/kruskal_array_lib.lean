import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_quicksort_lib
namespace KruskalUnionFind
open AUXLib SumLib GraphLib GraphLib.undirected.undirected_basic MaxMinLib
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
set_option maxHeartbeats 2000000
noncomputable section

theorem array_vertex_count {n m:Int} {f t w:List Int} {g:G} (hm:array_graph n m f t w g) :
    KruskalUnionFind.graph_vertex_count g=n := by
  change Zlength g.graph_vertices.dedup=n
  rw [hm.1,List.dedup_eq_self.mpr (NoDup_Zrange 0 n),range_length n hm.2.2.1]

theorem array_edge_count {n m:Int} {f t w:List Int} {g:G} (hm:array_graph n m f t w g) :
    KruskalUnionFind.graph_edge_count g=m := by
  change Zlength g.graph_edges.dedup=m
  rw [hm.2.1,List.dedup_eq_self.mpr (NoDup_Zrange 0 m),range_length m hm.2.2.2.1]

theorem sorted_edge_facts {n m:Int} {ou ov ow eu ev ew order:List Int} {g:G} {i:Int}
    (hm:array_graph n m ou ov ow g)
    (hs:after_sorted_edge_of_input m ou ov ow eu ev ew order)
    (hg:gvalid g) (hi:0≤i ∧ i<m) :
    evalid g (Znth i order (-1)) ∧
    step_aux g (Znth i order (-1)) (Znth i eu 0) (Znth i ev 0) ∧
    weight g (Znth i order (-1))=some (Znth i ew 0) := by
  obtain ⟨he,hu,hv,hw⟩ := hs.1.2.2.2.2.2.2.2.2 i hi
  have hin := (In_Zrange 0 m (Znth i order (-1))).mp he
  obtain ⟨hf,ht,hweight⟩ := hm.2.2.2.2.2.2.2 (Znth i order (-1)) hin
  have hevalid : evalid g (Znth i order (-1)) := by change Znth i order (-1)∈g.graph_edges; rw [hm.2.1]; exact hin
  refine ⟨hevalid,⟨hevalid,?_,Or.inl ⟨?_,?_⟩⟩,?_⟩
  · obtain ⟨a,b,hab⟩ := hg _ hevalid
    exact hab.2.1
  · change Znth i eu 0=g.graph_from (Znth i order (-1)); exact hu.trans hf.symm
  · change Znth i ev 0=g.graph_to (Znth i order (-1)); exact hv.trans ht.symm
  · change some (g.graph_weight (Znth i order (-1)))=some (Znth i ew 0)
    exact congrArg some (hweight.trans hw.symm)

theorem selected_sorted_edge {n m i chosen:Int} {ou ov ow eu ev ew order:List Int}
    {g:G} {s:St} {repr:Int → Int}
    (hm:array_graph n m ou ov ow g)
    (hs:after_sorted_edge_of_input m ou ov ow eu ev ew order) (hg:gvalid g)
    (hscan:kruskal_scan_state g order i chosen s)
    (hc:union_find_connectivity_matches_state g s repr)
    (hne:repr (Znth i eu 0)≠repr (Znth i ev 0)) (hi:0≤i ∧ i<m) :
    selected_edge_is_min_edge g order i s (Znth i order (-1)) ∧
    selected_edge_pair g (Znth i order (-1)) (Znth i eu 0) (Znth i ev 0) ∧
    weight g (Znth i order (-1))=some (Znth i ew 0) := by
  obtain ⟨he,hstep,hw⟩ := sorted_edge_facts hm hs hg hi
  have hsel : state_selectable_edge g s (Znth i order (-1)) := by
    refine ⟨he,?_⟩
    intro x y hxy hreach
    have hu := step_vvalid1 g _ _ _ hstep
    have hv := step_vvalid2 g _ _ _ hstep
    rcases GraphLib.step_aux_unique_undirected g _ _ _ x y hg hstep hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hne ((hc _ _ hu hv).mpr hreach)
    · exact hne ((hc _ _ hv hu).mpr hreach).symm
  refine ⟨⟨rfl,hsel,⟨hsel,?_⟩⟩,hstep,hw⟩
  intro e hes
  have hin : e∈Zrange 0 m := by have he:=hes.1; change e∈g.graph_edges at he; rwa [hm.2.1] at he
  have hperm := hs.1.2.2.2.2.2.2.2.1
  have hlen := hs.1.2.2.2.2.2.2.1
  obtain ⟨j,hj,hje⟩ := mem_Znth_index order e (-1) (hperm.mem_iff.mpr hin)
  have hjm : j<m := by omega
  have hij : i≤j := by
    by_contra h
    have hn := hscan.2.2.2.2.2 j (by omega)
    exact hn (hje.symm ▸ hes)
  by_cases heq : i=j
  · subst j; rw [hje]; exact Z_op_le_refl _
  · have hweight := (sorted_edge_facts hm hs hg ⟨hj.1,hjm⟩).2.2
    rw [←hje,hw,hweight]
    exact hs.2 i j (by omega) hj.2
end
end KruskalUnionFind
