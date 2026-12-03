import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_initial
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
noncomputable section

theorem dfs_finish_schedule_step (g:AdjGraph) (start fuel:Int) (hs:0≤start) (hf:0<fuel) :
    dfs_finish_schedule g start fuel=if_else (fun s => s.visited1 start)
      (dfs_finish_schedule g (start+1) (fuel-1))
      (dfs_finish g start ;; dfs_finish_schedule g (start+1) (fuel-1)) := by
  unfold dfs_finish_schedule
  rw [show fuel.toNat=(fuel-1).toNat+1 by omega,finish_schedule_iter]
  have he:Int.ofNat start.toNat=start := by simp only [Int.ofNat_eq_coe]; omega
  rw [he,show (start+1).toNat=start.toNat+1 by omega]

theorem finish_schedule_unvisited {g:AdjGraph} {col row vis fin:List Int} {clock u n:Int}
    {X:Unit → KSt → Prop} (hu:0≤u ∧ u<n) (hn:g.adj_verts=n) (hz:Znth u vis 0=0)
    (hs:safeExec (pre_dfs1_sequence g col row vis fin clock) (dfs_finish_schedule g u (n-u)) X) :
    safeExec (pre_dfs1_sequence g col row vis fin clock)
      (dfs_finish g u ;; dfs_finish_schedule g (u+1) ((n-u)-1)) X := by
  rcases hs with ⟨s,hp,hs⟩
  refine ⟨s,hp,?_⟩
  rw [dfs_finish_schedule_step g u (n-u) hu.1 (by omega)] at hs
  have hu':adj_vvalid g u := ⟨hu.1,by omega⟩
  exact safe_bind_pick ((wp_choice _ _ _ s).mp hs).2 (r:=()) (t:=s)
    ⟨rfl,fun h => ((hp.1 u hu').mp h) hz⟩

theorem finish_schedule_visited {g:AdjGraph} {col row vis fin:List Int} {clock u n:Int}
    {X:Unit → KSt → Prop} (hu:0≤u ∧ u<n) (hn:g.adj_verts=n) (hz:Znth u vis 0≠0)
    (hs:safeExec (pre_dfs1_sequence g col row vis fin clock) (dfs_finish_schedule g u (n-u)) X) :
    safeExec (pre_dfs1_sequence g col row vis fin clock)
      (dfs_finish_schedule g (u+1) (n-(u+1))) X := by
  rcases hs with ⟨s,hp,hs⟩
  refine ⟨s,hp,?_⟩
  rw [dfs_finish_schedule_step g u (n-u) hu.1 (by omega)] at hs
  have hu':adj_vvalid g u := ⟨hu.1,by omega⟩
  have h:=safe_bind_pick ((wp_choice _ _ _ s).mp hs).1 (r:=()) (t:=s) ⟨rfl,(hp.1 u hu').mpr hz⟩
  rwa [show n-u-1=n-(u+1) by omega] at h

theorem prefix_zero_replace {l:List Int} {n u:Int} (hl:Zlength l=n) (hu:0≤u ∧ u<n)
    (hz:∀i,0≤i ∧ i<u → Znth i l 0=0) : ∀i,0≤i ∧ i<u+1 → Znth i (replace_Znth u 0 l) 0=0 := by
  intro i hi
  by_cases he:i=u
  · subst i; exact Znth_replace_Znth_Same 0 l u 0 (by omega)
  · rw [Znth_replace_Znth_Diff 0 l u i 0 (by omega) (by omega) (Ne.symm he)]
    exact hz i ⟨hi.1,by omega⟩
end
end Kosaraju
