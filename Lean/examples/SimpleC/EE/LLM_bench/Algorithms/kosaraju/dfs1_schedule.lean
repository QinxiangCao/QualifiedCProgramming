import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_frame
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
noncomputable section

theorem count_pred_false {A:Type} (l:List A) : count_pred (fun _ => False) l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [count_pred,if_false,ih]
theorem dfs1_inv_initial (g:AdjGraph) : DFSFinishInv g init_st := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · change 0=count_pred (fun (_:Int) => (0:Nat)≠0) (bijective_listV g)
    simp only [ne_eq,not_true_eq_false,count_pred_false]
  · intro v h; rfl
  · exact Nat.zero_le _
  · intro v h; exact False.elim h
  · intro v h hv; exact hv
  · intro v h; rfl

theorem finish_schedule_frame (g:AdjGraph) (hg:AdjGraphValid g) (roots:Nat → Int) (fuel:Nat) :
    ∀start base,(∀i,start≤i ∧ i<start+fuel → adj_vvalid g (roots i)) → DFSFinishInv g base →
    Hoare (fun s => s=base) (finish_schedule_iter g roots start fuel)
      (fun _ s => finish_frame g base s ∧ ∀i,start≤i ∧ i<start+fuel → s.visited1 (roots i)) := by
  induction fuel with
  | zero =>
    intro start base hv hi
    apply Hoare_ret
    rintro s rfl
    exact ⟨⟨hi,fun _ h => h,fun _ _ => rfl,rfl,rfl,rfl⟩,fun i h => False.elim (by omega)⟩
  | succ fuel ih =>
    intro start base hv hi
    rw [finish_schedule_iter]
    apply Hoare_choice
    · apply Hoare_assumeS_bind
      apply Hoare_state_intro
      rintro a ⟨he,hm⟩
      subst a
      apply Hoare_cons_post _ _ _ _ _ (ih (start+1) base (fun i h => hv i ⟨by omega,by omega⟩) hi)
      intro r s hs
      refine ⟨hs.1,?_⟩
      intro i h
      by_cases he:i=start
      · subst i; exact hs.1.2.1 _ hm
      · exact hs.2 i ⟨by omega,by omega⟩
    · apply Hoare_assumeS_bind
      apply Hoare_state_intro
      rintro a ⟨he,hm⟩
      subst a
      apply Hoare_bind _ (fun _ s => finish_frame g base s ∧ s.visited1 (roots start))
      · apply Hoare_cons_pre _ _ _ _ _ (dfs_finish_frame g hg (roots start) base)
        intro s he; exact ⟨he,hi,hm,hv start ⟨le_refl _,by omega⟩⟩
      · intro _
        apply Hoare_state_intro
        intro mid hmid
        apply Hoare_cons_post _ _ _ _ _ (ih (start+1) mid (fun i h => hv i ⟨by omega,by omega⟩) hmid.1.1)
        intro r s hs
        refine ⟨finish_frame_trans hmid.1 hs.1,?_⟩
        intro i h
        by_cases he:i=start
        · subst i; exact hs.1.2.1 _ hmid.2
        · exact hs.2 i ⟨by omega,by omega⟩

theorem dfs_finish_schedule_noerr (g:AdjGraph) (hg:AdjGraphValid g) (n:Int)
    (hn:g.adj_verts=n) (hpos:0≤n) : ¬(dfs_finish_schedule g 0 n).err init_st := by
  have h:=finish_schedule_frame g hg Int.ofNat n.toNat 0 init_st (by
    intro i hi
    change 0≤Int.ofNat i ∧ Int.ofNat i<g.adj_verts
    simp only [Int.ofNat_eq_coe]
    omega) (dfs1_inv_initial g)
  exact h.2 init_st rfl

theorem dfs_finish_schedule_done (g:AdjGraph) (start:Int) (fuel:Int) (hf:fuel≤0) :
    dfs_finish_schedule g start fuel=MonadErr.ret () := by
  unfold dfs_finish_schedule
  rw [show fuel.toNat=0 by omega]
  rfl
end
end Kosaraju
