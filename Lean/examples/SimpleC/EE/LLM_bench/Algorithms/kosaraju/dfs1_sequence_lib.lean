import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
set_option linter.unusedVariables false
noncomputable section

theorem count_nonzero_bounds (l:List Int) : 0≤count_nonzero l ∧ count_nonzero l≤Zlength l := by
  induction l with
  | nil => exact ⟨le_refl _,le_refl _⟩
  | cons a l ih =>
    simp only [count_nonzero,Zlength_cons]
    split <;> omega

theorem count_nonzero_replace_nth (l:List Int) (i:Nat) (v:Int) (hi:i<l.length) :
    count_nonzero (replace_nth i l v)=count_nonzero l-(if l.getD i 0=0 then 0 else 1)+(if v=0 then 0 else 1) := by
  induction l generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a l ih =>
    cases i with
    | zero => simp only [replace_nth,count_nonzero,List.getD_cons_zero]; omega
    | succ i =>
      have hi':i<l.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi
      simp only [replace_nth,count_nonzero,List.getD_cons_succ,ih i hi']
      omega

theorem count_nonzero_replace_zero_one {l:List Int} {i:Int} (hi:0≤i ∧ i<Zlength l)
    (hz:Znth i l 0=0) : count_nonzero (replace_Znth i 1 l)=count_nonzero l+1 := by
  unfold replace_Znth
  have hin:i.toNat<l.length := by simp only [Zlength,Int.ofNat_eq_coe] at hi; omega
  have h := count_nonzero_replace_nth l i.toNat 1 hin
  change l.getD i.toNat 0=0 at hz
  simpa only [hz,Int.one_ne_zero,if_false,ite_true,sub_zero] using h

theorem finish_prefix_root_fresh {fin vis:List Int} {clock n root:Int}
    (h:dfs1_finish_prefix_marked fin vis clock n) (hz:Znth root vis 0=0) :
    dfs1_root_not_in_finish_prefix fin clock root := by
  intro t ht he
  exact (he ▸ (h t ht).2) hz

theorem active_extension_entry {g:AdjGraph} {vis fin:List Int} {clock root:Int}
    (ht:0≤clock ∧ clock≤g.adj_verts) (hlen:Zlength vis=g.adj_verts)
    (hr:adj_vvalid g root) (hz:Znth root vis 0=0)
    (hm:dfs1_finish_prefix_marked fin vis clock g.adj_verts) :
    dfs1_active_sequence_extension g vis fin clock (replace_Znth root 1 vis) fin clock root := by
  have hr':0≤root ∧ root<Zlength vis := hlen ▸ hr
  refine ⟨⟨⟨ht.1,le_refl _,ht.2⟩,?_,?_,?_,?_⟩,finish_prefix_root_fresh hm hz⟩
  · intro v hv hm
    have hv':0≤v ∧ v<Zlength vis := hlen ▸ hv
    rw [Znth_replace_Znth_Diff 0 vis root v 1 hr' hv' (by intro h; subst v; exact hm hz)]
    exact hm
  · rw [Znth_replace_Znth_Same 0 vis root 1 hr']; omega
  · intro t ht; rfl
  · intro v hv hm t ht; omega

theorem active_extension_recurse {g:AdjGraph} {vis0 fin0 vis1 fin1 vis2 fin2:List Int}
    {t0 t1 t2 root child:Int} (hr:adj_vvalid g root)
    (hp:dfs1_active_sequence_extension g vis0 fin0 t0 vis1 fin1 t1 root)
    (hc:dfs1_sequence_extension g vis1 fin1 t1 vis2 fin2 t2 child) :
    dfs1_active_sequence_extension g vis0 fin0 t0 vis2 fin2 t2 root := by
  rcases hp with ⟨⟨ht,hm,hroot,hprefix,hnew⟩,hfresh⟩
  rcases hc with ⟨ht',hm',hchild,hprefix',hnew'⟩
  refine ⟨⟨⟨ht.1,by omega,ht'.2.2⟩,fun v hv h => hm' v hv (hm v hv h),hm' root hr hroot,?_,?_⟩,?_⟩
  · intro t ht0
    rw [hprefix' t ⟨ht0.1,by omega⟩,hprefix t ht0]
  · intro v hv h t htr
    by_cases hlt:t<t1
    · rw [hprefix' t ⟨by omega,hlt⟩]
      exact hnew v hv h t ⟨htr.1,hlt⟩
    · exact hnew' v hv (hm v hv h) t ⟨by omega,htr.2⟩
  · intro t htr
    by_cases hlt:t<t1
    · rw [hprefix' t ⟨htr.1,hlt⟩]
      exact hfresh t ⟨htr.1,hlt⟩
    · exact hnew' root hr hroot t ⟨by omega,htr.2⟩

theorem active_extension_close {g:AdjGraph} {vis0 fin0 vis1 fin1:List Int} {t0 t1 root:Int}
    (hp:dfs1_active_sequence_extension g vis0 fin0 t0 vis1 fin1 t1 root)
    (hlen:Zlength fin1=g.adj_verts) (ht:0≤t1 ∧ t1<g.adj_verts) (hz:Znth root vis0 0=0) :
    dfs1_sequence_extension g vis0 fin0 t0 vis1 (replace_Znth t1 root fin1) (t1+1) root := by
  rcases hp with ⟨⟨hbounds,hm,hroot,hprefix,hnew⟩,hfresh⟩
  have ht':0≤t1 ∧ t1<Zlength fin1 := hlen ▸ ht
  refine ⟨⟨hbounds.1,by omega,by omega⟩,hm,hroot,?_,?_⟩
  · intro t htr
    rw [Znth_replace_Znth_Diff 0 fin1 t1 t root ht' (by omega) (by omega)]
    exact hprefix t htr
  · intro v hv hm t htr
    by_cases he:t=t1
    · subst t
      rw [Znth_replace_Znth_Same 0 fin1 t1 root ht']
      intro h; subst v; exact hm hz
    · rw [Znth_replace_Znth_Diff 0 fin1 t1 t root ht' (by omega) (Ne.symm he)]
      exact hnew v hv hm t ⟨htr.1,by omega⟩

theorem finish_prefix_extend {fin vis:List Int} {clock n root:Int}
    (hm:dfs1_finish_prefix_marked fin vis clock n) (hlen:Zlength fin=n)
    (ht:0≤clock ∧ clock<n) (hr:0≤root ∧ root<n) (hv:Znth root vis 0≠0) :
    dfs1_finish_prefix_marked (replace_Znth clock root fin) vis (clock+1) n := by
  intro t htr
  by_cases he:t=clock
  · subst t
    rw [Znth_replace_Znth_Same 0 fin clock root (by omega)]
    exact ⟨hr,hv⟩
  · rw [Znth_replace_Znth_Diff 0 fin clock t root (by omega) (by omega) (Ne.symm he)]
    exact hm t ⟨htr.1,by omega⟩
end
end Kosaraju
