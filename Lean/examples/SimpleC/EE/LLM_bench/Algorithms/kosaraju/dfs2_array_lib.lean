import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option linter.unusedVariables false
noncomputable section

theorem csr_wf2_replace {g:AdjGraph} {col row vis sid:List Int} (u a b:Int)
    (h:csr_wf2 g col row vis sid) :
    csr_wf2 g col row (replace_Znth u a vis) (replace_Znth u b sid) := by
  unfold csr_wf2 csr_wf1 at *
  simpa only [Zlength_replace_Znth] using h

theorem visit2_pre_step {g:AdjGraph} {col row vis sid:List Int} {root u:Int}
    (hlen:Zlength vis=g.adj_verts) (hu:adj_vvalid g u) :
    hs_eval (visit2 u) (pre_dfs2 g col row vis sid root)
      (pre_dfs2 g col row (replace_Znth u 1 vis) sid root) () := by
  classical
  change 0≤u ∧ u<g.adj_verts at hu
  intro s hs
  let t : KSt := { s with visited2 := fun v => s.visited2 v ∨ v=u }
  refine ⟨t,?_,?_,hs.2⟩
  · exact ⟨fun _ => Iff.rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro v hv
    change 0≤v ∧ v<g.adj_verts at hv
    change (s.visited2 v ∨ v=u) ↔ _
    by_cases he:v=u
    · subst v
      rw [Znth_replace_Znth_Same 0 vis u 1 (by constructor <;> omega)]
      simp only [or_true,ne_eq,Int.one_ne_zero,not_false_eq_true]
    · rw [Znth_replace_Znth_Diff 0 vis u v 1 (by constructor <;> omega) (by constructor <;> omega) (Ne.symm he)]
      exact (or_iff_left he).trans (hs.1 v hv)

theorem set_scc_id_pre_step {g:AdjGraph} {col row vis sid:List Int} {root u rootv:Int}
    (hlen:Zlength sid=g.adj_verts) (hu:adj_vvalid g u) (hr:adj_vvalid g root) :
    hs_eval (set_scc_id u root) (pre_dfs2 g col row vis sid rootv)
      (pre_dfs2 g col row vis (replace_Znth u (Znth root sid 0) sid) rootv) () := by
  classical
  change 0≤u ∧ u<g.adj_verts at hu
  intro s hs
  let t : KSt := {s with scc_id := fun v => if v=u then s.scc_id root else s.scc_id v}
  refine ⟨t,?_,hs.1,?_⟩
  · refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl⟩
    · exact if_pos rfl
    · intro v hv; exact if_neg hv
  · intro v hv
    change 0≤v ∧ v<g.adj_verts at hv
    change (if v=u then s.scc_id root else s.scc_id v)=_
    by_cases he:v=u
    · subst v
      rw [if_pos rfl,Znth_replace_Znth_Same 0 sid u (Znth root sid 0) (by constructor <;> omega)]
      exact hs.2 root hr
    · rw [if_neg he,Znth_replace_Znth_Diff 0 sid u v (Znth root sid 0) (by constructor <;> omega) (by constructor <;> omega) (Ne.symm he)]
      exact hs.2 v hv

theorem dfs2_pre_state {g:AdjGraph} (col row vis sid:List Int) (root n:Int) (hn:g.adj_verts=n) :
    pre_dfs2 g col row vis sid root (dfs2_phase2_state [] vis sid n) := by
  constructor
  · intro v hv
    change ((0≤v ∧ v<n) ∧ Znth v vis 0≠0) ↔ _
    exact and_iff_right (hn ▸ hv)
  · intro v hv; rfl

theorem safe_from_hoare {P:KSt → Prop} {c:program KSt Unit} {X:Unit → KSt → Prop}
    {s:KSt} (hp:P s) (h:Hoare (fun t => t=s) c X) : safeExec P c X := by
  exact ⟨s,hp,h.2 s rfl,fun a t ht => h.1 a s t rfl ht⟩

theorem dfs2_cursor_visited {g:AdjGraph} {col row vis sid:List Int} {root u i rootv:Int}
    {X:Unit → KSt → Prop} (hv:adj_vvalid g (Znth i col 0)) (hi:i<csr_hi u row)
    (hm:Znth (Znth i col 0) vis 0≠0)
    (hs:safeExec (pre_dfs2 g col row vis sid rootv) (dfs_scc_from g col row root u i) X) :
    safeExec (pre_dfs2 g col row vis sid rootv) (dfs_scc_from g col row root u (i+1)) X := by
  rcases hs with ⟨s,hp,hs⟩
  refine ⟨s,hp,?_⟩
  rw [dfs_scc_from_step g col row root u i hi] at hs
  have hv' := (hp.1 _ hv).mpr hm
  exact (wp_bind _ _ _ s).mp ((wp_choice _ _ _ s).mp hs).1 |>.2 () s ⟨rfl,hv'⟩

theorem dfs2_cursor_unvisited {g:AdjGraph} {col row vis sid:List Int} {root u i rootv:Int}
    {X:Unit → KSt → Prop} (hv:adj_vvalid g (Znth i col 0)) (hi:i<csr_hi u row)
    (hm:Znth (Znth i col 0) vis 0=0)
    (hs:safeExec (pre_dfs2 g col row vis sid rootv) (dfs_scc_from g col row root u i) X) :
    safeExec (pre_dfs2 g col row vis sid rootv)
      (dfs_scc g root (Znth i col 0) ;; dfs_scc_from g col row root u (i+1)) X := by
  rcases hs with ⟨s,hp,hs⟩
  refine ⟨s,hp,?_⟩
  rw [dfs_scc_from_step g col row root u i hi] at hs
  have hv' : ¬s.visited2 (Znth i col 0) := fun h => ((hp.1 _ hv).mp h) hm
  exact (wp_bind _ _ _ s).mp ((wp_choice _ _ _ s).mp hs).2 |>.2 () s ⟨rfl,hv'⟩
end
end Kosaraju
