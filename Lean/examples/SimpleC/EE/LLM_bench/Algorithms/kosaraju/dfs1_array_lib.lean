import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_refinement
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

theorem visit1_pre_step {g:AdjGraph} {col row vis fin:List Int} {clock u:Int}
    (hlen:Zlength vis=g.adj_verts) (hu:adj_vvalid g u) :
    hs_eval (visit1 u) (pre_dfs1_sequence g col row vis fin clock)
      (pre_dfs1_sequence g col row (replace_Znth u 1 vis) fin clock) () := by
  classical
  intro s hs
  let t : KSt := {s with visited1 := fun v => s.visited1 v ∨ v=u}
  refine ⟨t,⟨fun _ => Iff.rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,hs.2.2⟩
  · intro v hv
    change (s.visited1 v ∨ v=u) ↔ _
    have hu':0≤u ∧ u<Zlength vis := hlen ▸ hu
    have hv':0≤v ∧ v<Zlength vis := hlen ▸ hv
    by_cases he:v=u
    · subst v
      rw [Znth_replace_Znth_Same 0 vis u 1 hu']
      simp only [or_true,ne_eq,Int.one_ne_zero,not_false_eq_true]
    · rw [Znth_replace_Znth_Diff 0 vis u v 1 hu' hv' (Ne.symm he)]
      exact (or_iff_left he).trans (hs.1 v hv)
  · intro v hv hmark
    rcases hmark with hmark|rfl
    · exact hs.2.1 v hv hmark
    · exact hv hu

theorem dfs1_entry_close {g:AdjGraph} {col row vis fin:List Int} {clock u:Int}
    {X:Unit → KSt → Prop} (hw:csr_wf1 g col row vis fin) (hf:csr1_faithful g col row)
    (hu:adj_vvalid g u)
    (hs:safeExec (pre_dfs1_sequence g col row vis fin clock) (dfs_finish g u) X) :
    safeExec (pre_dfs1_sequence g col row (replace_Znth u 1 vis) fin clock)
      (dfs_finish_from g col row u (csr_lo u row)) X := by
  have hseq : safeExec (pre_dfs1_sequence g col row vis fin clock)
      (visit1 u ;; finish_rest g u (fun _ => False)) X := by
    rcases hs with ⟨s,hp,hs⟩
    exact ⟨s,hp,(wp_progequiv _ _ X (dfs_finish_unfold g u) s).mpr hs⟩
  have hmark := highstepbind_derive _ _ _ () _ (visit1_pre_step hw.2.2.1 hu) X hseq
  rcases hmark with ⟨s,hp,hs⟩
  refine ⟨s,hp,dfs_finish_cursor_sim hw hf hu _ _ s _ X rfl (le_refl _) ?_ ?_ hs⟩
  · intro e he; exact False.elim he
  · intro j hj; omega

theorem set_finish_sequence_step {g:AdjGraph} {col row vis fin:List Int} {clock u:Int} {s:KSt}
    (hp:pre_dfs1_sequence g col row vis fin clock s) (hu:adj_vvalid g u)
    (ht:0≤clock ∧ clock<g.adj_verts) (hfresh:dfs1_root_not_in_finish_prefix fin clock u) :
    ∃t,(set_finish u s.timer).nrm s () t ∧
      pre_dfs1_sequence g col row vis (replace_Znth clock u fin) (clock+1) t := by
  classical
  let t : KSt := {s with timer:=s.timer+1,finish:=fun v => if v=u then s.timer+1 else s.finish v}
  rcases hp with ⟨hvis,houtside,hbounds,hflen,htimer,hentries,hcover,hscope⟩
  have hclock:0≤clock ∧ clock<Zlength fin := hflen ▸ ht
  have htimer' : s.timer+1=(clock+1).toNat := by omega
  refine ⟨t,?_,hvis,houtside,⟨by omega,by omega⟩,?_,htimer',?_,?_,?_⟩
  · refine ⟨rfl,?_,?_,rfl,rfl,rfl,rfl⟩
    · exact if_pos rfl
    · intro v hv; exact if_neg hv
  · exact (Zlength_replace_Znth fin clock u).trans hflen
  · intro j hj
    by_cases he:j=clock
    · subst j
      rw [Znth_replace_Znth_Same 0 fin clock u hclock]
      refine ⟨hu,?_⟩
      change (if u=u then s.timer+1 else s.finish u)=clock.toNat+1
      rw [if_pos rfl,htimer]
    · have hj':0≤j ∧ j<clock := ⟨hj.1,by omega⟩
      rw [Znth_replace_Znth_Diff 0 fin clock j u hclock (by omega) (Ne.symm he)]
      refine ⟨(hentries j hj').1,?_⟩
      change (if Znth j fin 0=u then s.timer+1 else s.finish (Znth j fin 0))=j.toNat+1
      rw [if_neg (hfresh j hj')]
      exact (hentries j hj').2
  · intro v hv hfinished
    by_cases he:v=u
    · subst v
      exact ⟨clock,⟨ht.1,by omega⟩,Znth_replace_Znth_Same 0 fin clock u hclock⟩
    · change (if v=u then s.timer+1 else s.finish v)≠0 at hfinished
      rw [if_neg he] at hfinished
      rcases hcover v hv hfinished with ⟨j,hj,hej⟩
      refine ⟨j,⟨hj.1,by omega⟩,?_⟩
      rw [Znth_replace_Znth_Diff 0 fin clock j u hclock (by omega) (by omega)]
      exact hej
  · intro v hv
    have hne:v≠u := by intro h; subst v; exact hv hu
    change (if v=u then s.timer+1 else s.finish v)=0
    rw [if_neg hne,hscope v hv]

theorem dfs1_return_close {g:AdjGraph} {col row vis fin:List Int} {clock u i:Int}
    {X:Unit → KSt → Prop} (hu:adj_vvalid g u) (ht:0≤clock ∧ clock<g.adj_verts)
    (hfresh:dfs1_root_not_in_finish_prefix fin clock u) (hi:csr_hi u row≤i)
    (hs:safeExec (pre_dfs1_sequence g col row vis fin clock) (dfs_finish_from g col row u i) X) :
    safeExec (pre_dfs1_sequence g col row vis (replace_Znth clock u fin) (clock+1)) (MonadErr.ret ()) X := by
  rw [dfs_finish_from_exit g col row u i hi] at hs
  rcases hs with ⟨s,hp,hs⟩
  have h1 := (wp_bind _ _ _ s).mp hs
  have h2 := (wp_assertS _ _ s).mp h1 |>.2
  have h3 := (wp_bind _ _ _ s).mp h2
  have h4 := (wp_assertS _ _ s).mp h3 |>.2
  have h5 := safe_bind_pick h4 (r:=s.timer) (t:=s) ⟨rfl,rfl⟩
  rcases set_finish_sequence_step hp hu ht hfresh with ⟨t,hstep,hpre⟩
  exact ⟨t,hpre,(wp_ret _ _ t).mpr (h5.2 () t hstep)⟩
end
end Kosaraju
