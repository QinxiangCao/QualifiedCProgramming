import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_refinement
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
set_option linter.unusedVariables false
noncomputable section

theorem mark_entry {vis sid:List Int} {n u root:Int}
    (hv:Zlength vis=n) (hs:Zlength sid=n) (hu:0≤u ∧ u<n) (hr:0≤root ∧ root<n)
    (hz:Znth u vis 0=0) (hroot:u=root ∨ Znth root vis 0≠0) :
    Znth u (replace_Znth u 1 vis) 0≠0 ∧
    Znth root (replace_Znth u 1 vis) 0≠0 ∧
    (∀w,(0≤w ∧ w<n) → Znth w vis 0≠0 → Znth w (replace_Znth u 1 vis) 0≠0) ∧
    (∀w,(0≤w ∧ w<n) → Znth w vis 0≠0 →
      Znth w (replace_Znth u (Znth root sid 0) sid) 0=Znth w sid 0) ∧
    (∀w,(0≤w ∧ w<n) → Znth w (replace_Znth u 1 vis) 0≠0 → Znth w vis 0=0 →
      Znth w (replace_Znth u (Znth root sid 0) sid) 0=Znth root sid 0) := by
  have hmarked : Znth u (replace_Znth u 1 vis) 0≠0 := by
    rw [Znth_replace_Znth_Same 0 vis u 1 (by omega)]
    omega
  have hmono : ∀w,(0≤w ∧ w<n) → Znth w vis 0≠0 → Znth w (replace_Znth u 1 vis) 0≠0 := by
    intro w hw hm
    have hne:u≠w := by intro h; subst w; exact hm hz
    rw [Znth_replace_Znth_Diff 0 vis u w 1 (by omega) (by omega) hne]
    exact hm
  refine ⟨hmarked,?_,hmono,?_,?_⟩
  · rcases hroot with rfl|hroot
    · exact hmarked
    · exact hmono root hr hroot
  · intro w hw hm
    exact Znth_replace_Znth_Diff 0 sid u w (Znth root sid 0) (by omega) (by omega)
      (by intro h; subst w; exact hm hz)
  · intro w hw hm hz'
    by_cases h:u=w
    · subst w
      exact Znth_replace_Znth_Same 0 sid u (Znth root sid 0) (by omega)
    · rw [Znth_replace_Znth_Diff 0 vis u w 1 (by omega) (by omega) h] at hm
      exact False.elim (hm hz')

theorem dfs2_safe_true (g:AdjGraph) (col row vis sid:List Int) (root u rootv:Int) :
    safeExec (pre_dfs2 g col row vis sid rootv) (dfs_scc g root u) (fun _ _ => True) := by
  apply safe_from_hoare (dfs2_pre_state col row vis sid rootv g.adj_verts rfl)
  have h := dfs_scc_neighbor_visited g root u (dfs2_phase2_state [] vis sid g.adj_verts)
  exact ⟨fun _ _ _ _ _ => trivial,h.2⟩
end
end Kosaraju
