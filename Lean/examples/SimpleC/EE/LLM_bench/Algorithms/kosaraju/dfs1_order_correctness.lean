import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_order_model
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option maxHeartbeats 1000000
noncomputable section

theorem dfs_finish_order_post (g:AdjGraph) (hg:AdjGraphValid g) (u:Int) (base:KSt) :
    Hoare (fun s => s=base ∧ DFSFinishInv g base ∧ ¬base.visited1 u ∧ adj_vvalid g u)
      (dfs_finish g u) (fun _ s => FinishOrderPost g u base s) := by
  unfold dfs_finish
  apply Hoare_Rec_logicv (DFS_finish_f g)
    (fun u base s => s=base ∧ DFSFinishInv g base ∧ ¬base.visited1 u ∧ adj_vvalid g u)
    (fun u base _ s => FinishOrderPost g u base s) u base
  intro W ih u base
  apply Hoare_state_intro
  rintro start ⟨hstart,hinv,hnot,hu⟩
  subst start
  change Hoare (fun s => s=base)
    (visit1 u ;; repeat_break (finish_body g u W) (fun _ => False)) _
  apply Hoare_bind _ (fun _ s => FinishOrderLoop g u base s (fun _ => False))
  · constructor
    · rintro r s t rfl h; exact finish_order_loop_visit hg hinv hu hnot h
    · intro s hs he; exact he
  · intro _
    apply Hoare_repeat_break (finish_body g u W) (fun edges s => FinishOrderLoop g u base s edges)
    intro edges
    unfold finish_body
    apply Hoare_choice
    · apply Hoare_any_bind; intro e
      apply Hoare_any_bind; intro v
      apply Hoare_assumeS_bind
      apply Hoare_assumeS_bind
      apply Hoare_assumeS_bind
      apply Hoare_state_intro
      rintro a ⟨⟨⟨ha,_⟩,hv⟩,hstep⟩
      have he:e=(v,u) := hstep.1
      subst e
      apply Hoare_bind _ (fun pre s => pre=a ∧ s=a)
      · constructor
        · rintro pre s t rfl ⟨hpre,he⟩; exact ⟨hpre,he.symm⟩
        · intro s hs he; exact he
      · intro pre
        apply Hoare_state_intro
        rintro a' ⟨hpre,ha'⟩
        subst pre
        subst a'
        apply Hoare_bind _ (fun _ b => FinishOrderPost g v a b)
        · apply Hoare_cons_pre _ _ _ _ _ (ih v a)
          intro s he; exact ⟨he,ha.frame.1,hv,hstep.2.1⟩
        · intro _
          apply (Hoare_assertS_bind _ _ _ _ (fun s hs => ⟨hs.frame.1,hs.root,hs.frame.2.1⟩)).mpr
          apply Hoare_ret
          intro b hb
          exact finish_order_loop_recurse ha hv hstep hb
    · apply Hoare_assumeS_bind
      apply (Hoare_assertS_bind _ _ _ _ (fun s hs => hs.1.frame.1)).mpr
      apply (Hoare_assertS_bind _ _ _ _ (fun s hs => hs.1.frame.1.1.1)).mpr
      apply Hoare_state_intro
      rintro a ⟨ha,hclose⟩
      apply Hoare_bind _ (fun clock s => clock=a.timer ∧ s=a)
      · constructor
        · rintro clock s t rfl ⟨hc,he⟩; exact ⟨hc,he.symm⟩
        · intro s hs he; exact he
      · intro clock
        apply Hoare_state_intro
        rintro a' ⟨hclock,ha'⟩
        subst clock
        subst a'
        apply Hoare_bind _ (fun _ s => (set_finish u a.timer).nrm a () s)
        · constructor
          · rintro r s t rfl h; exact h
          · intro s hs he; exact he
        · intro _
          apply Hoare_ret
          intro b hb
          exact finish_order_loop_finish hg hinv hu hnot ha hclose hb
end
end Kosaraju
