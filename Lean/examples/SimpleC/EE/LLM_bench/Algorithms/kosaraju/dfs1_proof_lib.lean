import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_array_lib
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option linter.unusedVariables false
noncomputable section

theorem csr_wf1_vis_replace {g:AdjGraph} {col row vis fin:List Int} (u a:Int)
    (h:csr_wf1 g col row vis fin) : csr_wf1 g col row (replace_Znth u a vis) fin := by
  unfold csr_wf1 at *
  simpa only [Zlength_replace_Znth] using h
theorem csr_wf1_fin_replace {g:AdjGraph} {col row vis fin:List Int} (u a:Int)
    (h:csr_wf1 g col row vis fin) : csr_wf1 g col row vis (replace_Znth u a fin) := by
  unfold csr_wf1 at *
  simpa only [Zlength_replace_Znth] using h

theorem finish_prefix_mark_vis {fin vis:List Int} {clock n u:Int}
    (hm:dfs1_finish_prefix_marked fin vis clock n) (hlen:Zlength vis=n) (hu:0≤u ∧ u<n) :
    dfs1_finish_prefix_marked fin (replace_Znth u 1 vis) clock n := by
  intro t ht
  rcases hm t ht with ⟨hv,hmark⟩
  refine ⟨hv,?_⟩
  by_cases he:Znth t fin 0=u
  · rw [he,Znth_replace_Znth_Same 0 vis u 1 (by omega)]; omega
  · rw [Znth_replace_Znth_Diff 0 vis u (Znth t fin 0) 1 (by omega) (by omega) (Ne.symm he)]
    exact hmark

theorem dfs1_cursor_visited {g:AdjGraph} {col row vis fin:List Int} {clock u i:Int}
    {X:Unit → KSt → Prop} (hv:adj_vvalid g (Znth i col 0)) (hi:i<csr_hi u row)
    (hm:Znth (Znth i col 0) vis 0≠0)
    (hs:safeExec (pre_dfs1_sequence g col row vis fin clock) (dfs_finish_from g col row u i) X) :
    safeExec (pre_dfs1_sequence g col row vis fin clock) (dfs_finish_from g col row u (i+1)) X := by
  rcases hs with ⟨s,hp,hs⟩
  refine ⟨s,hp,?_⟩
  rw [dfs_finish_from_step g col row u i hi] at hs
  have hv' := (hp.1 _ hv).mpr hm
  exact safe_bind_pick ((wp_choice _ _ _ s).mp hs).1 (r:=()) (t:=s) ⟨rfl,hv'⟩

theorem dfs1_cursor_unvisited {g:AdjGraph} {col row vis fin:List Int} {clock u i:Int}
    {X:Unit → KSt → Prop} (hv:adj_vvalid g (Znth i col 0)) (hi:i<csr_hi u row)
    (hm:Znth (Znth i col 0) vis 0=0)
    (hs:safeExec (pre_dfs1_sequence g col row vis fin clock) (dfs_finish_from g col row u i) X) :
    safeExec (pre_dfs1_sequence g col row vis fin clock)
      (dfs_finish g (Znth i col 0) ;; dfs_finish_from g col row u (i+1)) X := by
  rcases hs with ⟨s,hp,hs⟩
  refine ⟨s,hp,?_⟩
  rw [dfs_finish_from_step g col row u i hi] at hs
  have hv' : ¬s.visited1 (Znth i col 0) := fun h => ((hp.1 _ hv).mp h) hm
  have h1 := safe_bind_pick ((wp_choice _ _ _ s).mp hs).2 (r:=()) (t:=s) ⟨rfl,hv'⟩
  have h2 := safe_bind_pick h1 (r:=s) (t:=s) ⟨rfl,rfl⟩
  have h3 := (wp_bind _ _ _ s).mp h2
  apply (wp_bind _ _ _ s).mpr
  refine ⟨h3.1,?_⟩
  intro r t ht
  have h4 := (wp_bind _ _ _ t).mp (h3.2 r t ht)
  exact (wp_assertS _ _ t).mp h4 |>.2

theorem active_surplus_recurse {vis0 vis1 vis2:List Int} {t0 t1 t2:Int}
    (hp:dfs1_active_timer_surplus vis0 vis1 t0 t1)
    (hc:dfs1_timer_surplus_preserved vis1 vis2 t1 t2) : dfs1_active_timer_surplus vis0 vis2 t0 t2 := by
  intro spare hs hb
  have h1 := hp spare hs hb
  have h2 := hc (spare+1) (by omega) (by omega)
  omega
theorem active_surplus_close {vis0 vis1:List Int} {t0 t1:Int}
    (hp:dfs1_active_timer_surplus vis0 vis1 t0 t1) : dfs1_timer_surplus_preserved vis0 vis1 t0 (t1+1) := by
  intro spare hs hb
  have h := hp spare hs hb
  omega
end
end Kosaraju
