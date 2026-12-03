import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_count
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option maxHeartbeats 1000000
noncomputable section

def finish_frame (g:AdjGraph) (base s:KSt) : Prop :=
  DFSFinishInv g s ∧ (∀v,base.visited1 v → s.visited1 v) ∧
  (∀v,base.visited1 v → s.finish v=base.finish v) ∧
  s.visited2=base.visited2 ∧ s.scc_id=base.scc_id ∧ s.scc_next=base.scc_next
def finish_loop_frame (g:AdjGraph) (u:Int) (base s:KSt) : Prop :=
  finish_frame g base s ∧ s.visited1 u ∧ s.finish u=base.finish u

theorem finish_frame_trans {g:AdjGraph} {a b c:KSt} (hab:finish_frame g a b)
    (hbc:finish_frame g b c) : finish_frame g a c := by
  exact ⟨hbc.1,fun v hv => hbc.2.1 v (hab.2.1 v hv),
    fun v hv => (hbc.2.2.1 v (hab.2.1 v hv)).trans (hab.2.2.1 v hv),
    hbc.2.2.2.1.trans hab.2.2.2.1,hbc.2.2.2.2.1.trans hab.2.2.2.2.1,
    hbc.2.2.2.2.2.trans hab.2.2.2.2.2⟩

theorem dfs_finish_frame (g:AdjGraph) (hg:AdjGraphValid g) (u:Int) (base:KSt) :
    Hoare (fun s => s=base ∧ DFSFinishInv g base ∧ ¬base.visited1 u ∧ adj_vvalid g u)
      (dfs_finish g u) (fun _ s => finish_frame g base s ∧ s.visited1 u) := by
  unfold dfs_finish
  apply Hoare_Rec_logicv (DFS_finish_f g)
    (fun u base s => s=base ∧ DFSFinishInv g base ∧ ¬base.visited1 u ∧ adj_vvalid g u)
    (fun u base _ s => finish_frame g base s ∧ s.visited1 u) u base
  intro W ih u base
  apply Hoare_state_intro
  rintro start ⟨hstart,hinv,hnot,hu⟩
  subst start
  change Hoare (fun s => s=base)
    (visit1 u ;; repeat_break (finish_body g u W) (fun _ => False)) _
  apply Hoare_bind _ (fun _ s => finish_loop_frame g u base s)
  · constructor
    · rintro r s t rfl h
      have hi:=dfs1_inv_visit hg hinv hu hnot h
      rcases h with ⟨hv,ht,hf,hv2,hsid,hnext⟩
      exact ⟨⟨hi,fun v hh => (hv v).mpr (Or.inl hh),fun _ _ => congrFun hf _,hv2,hsid,hnext⟩,
        (hv u).mpr (Or.inr rfl),congrFun hf u⟩
    · intro s hs he; exact he
  · intro _
    apply Hoare_repeat_break (finish_body g u W) (fun _ s => finish_loop_frame g u base s)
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
      apply Hoare_bind _ (fun pre s => pre=a ∧ s=a)
      · constructor
        · rintro pre s t rfl ⟨hpre,he⟩
          exact ⟨hpre,he.symm⟩
        · intro s hs he; exact he
      · intro pre
        apply Hoare_state_intro
        rintro a' ⟨hpre,ha'⟩
        subst pre
        subst a'
        apply Hoare_bind _ (fun _ b => finish_frame g a b ∧ b.visited1 v)
        · apply Hoare_cons_pre _ _ _ _ _ (ih v a)
          intro s he; exact ⟨he,ha.1.1,hv,hstep.2.1⟩
        · intro _
          apply (Hoare_assertS_bind _ _ _ _ (fun s hs => ⟨hs.1.1,hs.2,hs.1.2.1⟩)).mpr
          apply Hoare_ret
          intro b hb
          exact ⟨finish_frame_trans ha.1 hb.1,hb.1.2.1 u ha.2.1,
            (hb.1.2.2.1 u ha.2.1).trans ha.2.2⟩
    · apply Hoare_assumeS_bind
      apply (Hoare_assertS_bind _ _ _ _ (fun s hs => hs.1.1.1)).mpr
      apply (Hoare_assertS_bind _ _ _ _ (fun s hs => hs.1.1.1.1.1)).mpr
      apply Hoare_state_intro
      rintro a ⟨ha,_⟩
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
          have hz:a.finish u=0 := ha.2.2.trans (hinv.1.2.1 u hnot)
          have hi:=dfs1_inv_finish hg ha.1.1 hu ha.2.1 hz hb
          rcases hb with ⟨ht,hfu,hfo,hvis,hv2,hsid,hnext⟩
          refine ⟨⟨hi,?_,?_,hv2.trans ha.1.2.2.2.1,hsid.trans ha.1.2.2.2.2.1,
            hnext.trans ha.1.2.2.2.2.2⟩,?_⟩
          · intro v hv0; rw [hvis]; exact ha.1.2.1 v hv0
          · intro v hv0
            have hne:v≠u := by intro he; subst v; exact hnot hv0
            exact (hfo v hne).trans (ha.1.2.2.1 v hv0)
          · rw [hvis]; exact ha.2.1
end
end Kosaraju
