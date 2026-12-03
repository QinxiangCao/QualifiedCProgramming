import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_lib
namespace KruskalUnionFind
open AUXLib SumLib GraphLib
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
set_option maxHeartbeats 2000000
noncomputable section

theorem Znth_append_single (l:List Int) (a:Int) : Znth (Zlength l) (l++[a]) 0=a := by
  rw [app_Znth2 0 l [a] (Zlength l) (le_refl _)]
  simp only [Int.sub_self,Znth,Int.toNat_zero,List.getD_cons_zero]

theorem output_append {g:G} {s t:St} {chosen u v e w:Int} {ou ov ow:List Int}
    (hp:output_prefix_matches_state g chosen ou ov ow s)
    (ha:addEdge s.graph_in_state t.graph_in_state u v e) (hvalid:gvalid s.graph_in_state)
    (hw:weight g e=some w) :
    output_prefix_matches_state g (chosen+1) (ou++[u]) (ov++[v]) (ow++[w]) t := by
  obtain ⟨hc,hu,hv,hwlen,hentries,hcover⟩ := hp
  have hnewu : Znth chosen (ou++[u]) 0=u := hu ▸ Znth_append_single ou u
  have hnewv : Znth chosen (ov++[v]) 0=v := hv ▸ Znth_append_single ov v
  have hneww : Znth chosen (ow++[w]) 0=w := hwlen ▸ Znth_append_single ow w
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · rw [Zlength_app,hu]; rfl
  · rw [Zlength_app,hv]; rfl
  · rw [Zlength_app,hwlen]; rfl
  · intro i hi
    by_cases he:i=chosen
    · subst i
      refine ⟨e,(ha.addEdge_evalid e).mpr (Or.inr rfl),?_,?_⟩
      · rw [hnewu,hnewv]; exact addEdge2_new_step_uv _ _ _ _ _ ha
      · rw [hneww]; exact hw
    · have hi' : 0≤i ∧ i<chosen := by omega
      obtain ⟨a,ha',hs,hw'⟩ := hentries i hi'
      refine ⟨a,(ha.addEdge_evalid a).mpr (Or.inl ha'),?_,?_⟩
      · rw [Znth_append_left ou [u] i (by omega),Znth_append_left ov [v] i (by omega)]
        exact (ha.addEdge_step_aux _ _ a).mpr (Or.inl hs)
      · rw [Znth_append_left ow [w] i (by omega)]; exact hw'
  · intro a ha'
    rcases (ha.addEdge_evalid a).mp ha' with hold | rfl
    · obtain ⟨i,hi,hs,hw'⟩ := hcover a hold
      refine ⟨i,⟨hi.1,by omega⟩,?_,?_⟩
      · rw [Znth_append_left ou [u] i (by omega),Znth_append_left ov [v] i (by omega)]
        exact (ha.addEdge_step_aux _ _ a).mpr (Or.inl hs)
      · rw [Znth_append_left ow [w] i (by omega)]; exact hw'
    · refine ⟨chosen,⟨hc,by omega⟩,?_,?_⟩
      · rw [hnewu,hnewv]; exact addEdge2_new_step_uv _ _ _ _ _ ha
      · rw [hneww]; exact hw

theorem completed_output {g:G} {s:St} {chosen:Int} {ou ov ow:List Int}
    (hp:output_prefix_matches_state g chosen ou ov ow s)
    (hc:chosen=KruskalUnionFind.graph_vertex_count g-1) :
    kruskal_result_graph_matches_array ou ov ow g s.graph_in_state := by
  obtain ⟨hn,hu,hv,hw,hentries,hcover⟩ := hp
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · intro i hi
    exact hentries i (by have hh:=(In_Zrange 0 (KruskalUnionFind.graph_vertex_count g-1) i).mpr hi; omega)
  · intro e he
    obtain ⟨i,hi,hs,hw⟩ := hcover e he
    exact ⟨i,(In_Zrange 0 _ i).mp (by omega),hs,hw⟩
end
end KruskalUnionFind
