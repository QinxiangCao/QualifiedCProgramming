import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_order_correctness
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_schedule
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
noncomputable section

structure Phase1State (g:AdjGraph) (s:KSt) : Prop where
  closed : rev_closed g s
  inv : DFSFinishInv g s
  ordered : finish_order_on_marked g s
  finished : ∀v,s.visited1 v → s.finish v≠0

theorem phase1_state_initial (g:AdjGraph) : Phase1State g init_st := by
  refine ⟨?_,dfs1_inv_initial g,?_,?_⟩
  · intro v w hv; exact False.elim hv
  · intro a b ha; exact False.elim ha
  · intro v hv; exact False.elim hv

theorem phase1_state_after_dfs {g:AdjGraph} {u:Int} {base s:KSt} (hb:Phase1State g base)
    (h:FinishOrderPost g u base s) : Phase1State g s := by
  refine ⟨rev_closed_extend hb.closed h.frame.2.1 h.closed_new,h.frame.1,?_,?_⟩
  · intro a b ha hbb hr hnr
    by_cases hao:base.visited1 a
    · by_cases hbo:base.visited1 b
      · rcases hb.ordered a b hao hbo hr hnr with ⟨c,hmut,hlt⟩
        have hco:=hb.closed a c hao hmut.2
        refine ⟨c,hmut,?_⟩
        rw [h.frame.2.2.1 b hbo,h.frame.2.2.1 c hco]; exact hlt
      · exact False.elim (hbo (hb.closed a b hao hr))
    · by_cases hbo:base.visited1 b
      · refine ⟨a,⟨rev_refl g a,rev_refl g a⟩,?_⟩
        rw [h.frame.2.2.1 b hbo]
        exact lt_of_le_of_lt (hb.inv.1.2.2.2 b hbo) (h.strict_new a ha hao)
      · exact h.order (nonclosed_from_closed hb.closed u) a b ha hao hbb hbo hr hnr
  · intro v hv
    by_cases ho:base.visited1 v
    · rw [h.frame.2.2.1 v ho]; exact hb.finished v ho
    · have := h.strict_new v hv ho; omega

theorem phase1_schedule_state (g:AdjGraph) (hg:AdjGraphValid g) (roots:Nat → Int) (fuel:Nat) :
    ∀start base,(∀i,start≤i ∧ i<start+fuel → adj_vvalid g (roots i)) → Phase1State g base →
    Hoare (fun s => s=base) (finish_schedule_iter g roots start fuel)
      (fun _ s => Phase1State g s ∧ (∀v,base.visited1 v → s.visited1 v) ∧
        ∀i,start≤i ∧ i<start+fuel → s.visited1 (roots i)) := by
  induction fuel with
  | zero =>
    intro start base hv hb
    apply Hoare_ret
    intro s he; subst s
    exact ⟨hb,fun _ h => h,fun i hi => False.elim (by omega)⟩
  | succ fuel ih =>
    intro start base hv hb
    rw [finish_schedule_iter]
    apply Hoare_choice
    · apply Hoare_assumeS_bind
      apply Hoare_state_intro
      rintro a ⟨he,hm⟩
      subst a
      apply Hoare_cons_post _ _ _ _ _ (ih (start+1) base (fun i hi => hv i ⟨by omega,by omega⟩) hb)
      intro r s hs
      refine ⟨hs.1,hs.2.1,?_⟩
      intro i hi
      by_cases he:i=start
      · subst i; exact hs.2.1 _ hm
      · exact hs.2.2 i ⟨by omega,by omega⟩
    · apply Hoare_assumeS_bind
      apply Hoare_state_intro
      rintro a ⟨he,hm⟩
      subst a
      apply Hoare_bind _ (fun _ s => FinishOrderPost g (roots start) base s)
      · apply Hoare_cons_pre _ _ _ _ _ (dfs_finish_order_post g hg (roots start) base)
        intro s he; exact ⟨he,hb.inv,hm,hv start ⟨le_refl _,by omega⟩⟩
      · intro _
        apply Hoare_state_intro
        intro mid hmid
        apply Hoare_cons_post _ _ _ _ _
          (ih (start+1) mid (fun i hi => hv i ⟨by omega,by omega⟩) (phase1_state_after_dfs hb hmid))
        intro r s hs
        refine ⟨hs.1,fun v h => hs.2.1 v (hmid.frame.2.1 v h),?_⟩
        intro i hi
        by_cases he:i=start
        · subst i; exact hs.2.1 _ hmid.root
        · exact hs.2.2 i ⟨by omega,by omega⟩

theorem phase1_schedule_done {g:AdjGraph} {n:Int} {s:KSt} (hg:AdjGraphValid g)
    (hn:g.adj_verts=n) (hp:0≤n) (hr:(dfs_finish_schedule g 0 n).nrm init_st () s) :
    Phase1State g s ∧ ∀v,adj_vvalid g v → s.visited1 v := by
  have h:=phase1_schedule_state g hg Int.ofNat n.toNat 0 init_st (by
    intro i hi
    change 0≤Int.ofNat i ∧ Int.ofNat i<g.adj_verts
    simp only [Int.ofNat_eq_coe]; omega) (phase1_state_initial g)
  have hs:=h.1 () init_st s rfl hr
  refine ⟨hs.1,?_⟩
  intro v hv
  have hvi:0≤v ∧ v<n := hn ▸ hv
  have hd:=hs.2.2 v.toNat ⟨by omega,by omega⟩
  simpa only [Int.ofNat_eq_coe,Int.toNat_of_nonneg hvi.1] using hd
end
end Kosaraju
