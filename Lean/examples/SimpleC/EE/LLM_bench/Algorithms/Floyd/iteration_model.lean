import SimpleC.SL.LeanPrinterPrelude
import MonadLib.StateRelMonad.StateRelMonad
namespace SimpleC.EE.LLM_bench.Algorithms.Floyd.iteration_model
open AUXLib MonadLib.StateRelMonad
set_option maxHeartbeats 500000
theorem range_unfold {S A:Type} (lo hi:Int) (body:Int→A→program S A) (a:A):
    Sets.equiv (range_iter lo hi body a)
      (choice (MonadLib.StateRelMonad.bind (test' (lo<hi)) (fun _=>MonadLib.StateRelMonad.bind (body lo a) (range_iter (lo+1) hi body)))
        (MonadLib.StateRelMonad.bind (test' (lo≥hi)) (fun _=>ret a))):=by
  have h:=Rec_unfold (range_iter_f hi body) (by unfold range_iter_f;state_mono_cont_auto)
  exact h (lo,a)
theorem range_step_iff {S A:Type} (lo hi:Int) (body:Int→A→program S A) (a r:A) (s t:S) (hlt:lo<hi):
    range_iter lo hi body a s r t ↔ ∃b u,body lo a s b u ∧ range_iter (lo+1) hi body b u r t:=by
  rw[show _ ↔ _ from range_unfold lo hi body a s r t]
  constructor
  · rintro (⟨_,u,⟨_,he⟩,b,v,hb,hr⟩|⟨_,u,⟨hn,_⟩,_⟩)
    · subst u;exact ⟨b,v,hb,hr⟩
    · omega
  · rintro ⟨b,u,hb,hr⟩
    exact Or.inl ⟨(),s,⟨hlt,rfl⟩,b,u,hb,hr⟩
theorem range_done_iff {S A:Type} (lo hi:Int) (body:Int→A→program S A) (a r:A) (s t:S) (hle:hi≤lo):
    range_iter lo hi body a s r t ↔ r=a ∧ s=t:=by
  rw[show _ ↔ _ from range_unfold lo hi body a s r t]
  constructor
  · rintro (⟨_,u,⟨hn,_⟩,_⟩|⟨_,u,⟨_,he⟩,hr,ht⟩)
    · omega
    · exact ⟨hr,he.trans ht⟩
  · rintro ⟨rfl,rfl⟩
    exact Or.inr ⟨(),s,⟨hle,rfl⟩,rfl,rfl⟩
theorem range_preserves {S:Type} (lo hi:Int) (body:Int→Unit→program S Unit) (inv:Int→S→Prop)
    (hlo:lo≤hi) (hstep:∀i,lo≤i→i<hi→Hoare (inv i) (body i ()) (fun _=>inv (i+1))):
    Hoare (inv lo) (range_iter lo hi body ()) (fun _=>inv hi):=by
  have aux:∀fuel:Nat,∀i:Int,(hi-i).toNat=fuel→lo≤i→i≤hi→
      Hoare (inv i) (range_iter i hi body ()) (fun _=>inv hi):=by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | h fuel ih=>
      intro i he hli hih s a t hs hr
      by_cases hlt:i<hi
      · obtain ⟨b,u,hb,hu⟩:=(range_step_iff i hi body () a s t hlt).mp hr
        cases b
        have hinv:=hstep i hli hlt s () u hs hb
        exact ih (hi-(i+1)).toNat (by omega) (i+1) rfl (by omega) (by omega) u a t hinv hu
      · have hei:i=hi:=by omega
        obtain ⟨rfl,rfl⟩:=(range_done_iff i hi body () a s t (by omega)).mp hr
        rw[←hei]
        exact hs
  exact aux (hi-lo).toNat lo rfl (le_refl _) hlo
end SimpleC.EE.LLM_bench.Algorithms.Floyd.iteration_model
