import MonadLib.MonadErr.MonadErrHoarePartial

namespace MonadErrPartialTests
open MonadLib MonadErr AUXLib
open scoped MonadNotation

variable {S A B : Type} (P : S → Prop) (Q : A → S → Prop) (c : program S A)

example : Hoare_nrm P (assert False) (fun _ _ => False) := by
  rintro _ _ _ _ ⟨_, h⟩
  exact h

example : ¬ Hoare (fun _ : Unit => True) (assert False) (fun _ _ => True) :=
  fun h => h.2 () trivial (fun h => h)

example : Proper (equiv ==> Eq ==> Iff) (@Hoare_nrm S A P) := inferInstance

example (a : A) : Hoare_nrm P (MonadErr.ret a) (fun _ => P) := by hoare_nrm_auto
example (a : A) : Hoare_nrm P (choice (MonadErr.ret a) (MonadErr.ret a)) (fun _ => P) := by
  hoare_nrm_auto_s

example (hc : Hoare_nrm P c Q) : Hoare_nrm P (assert True ;; c) Q := by
  hoare_nrm_step

example (c₁ c₂ : program S A) (h₁ : Hoare_nrm P c₁ Q) (h₂ : Hoare_nrm P c₂ Q) :
    Hoare_nrm P (choice c₁ c₂) Q := by hoare_nrm_step

example (c₁ c₂ : program S A) (h : ∀ d, Hoare_nrm P d Q) :
    Hoare_nrm P (choice c₁ c₂) Q := by hoare_nrm_step

example (c₁ c₂ : program S A) (ready : program S A → Prop)
    (supply : ∀ d, ¬¬ ready d) (h : ∀ d, ready d → Hoare_nrm P d Q) :
    Hoare_nrm P (choice c₁ c₂) Q := by
  hoare_nrm_step
  · guard_target =ₛ Hoare_nrm P c₁ Q
    exact h _ (Classical.byContradiction (supply _))
  · guard_target =ₛ Hoare_nrm P c₂ Q
    exact h _ (Classical.byContradiction (supply _))

example (c₁ : program S B) (k : B → program S A)
    (h : ∀ a, Hoare_nrm (fun s => ∃ t, c₁.nrm t a s ∧ P t) (k a) Q) :
    Hoare_nrm P (MonadErr.bind c₁ k) Q := by
  fail_if_success hoare_nrm_step
  fail_if_success hoare_nrm_auto
  fail_if_success hoare_nrm_bind' Hoare_nrm_step
  hoare_nrm_bind Hoare_nrm_step
  exact h _

example (h : Hoare_nrm P c Q) : Hoare_nrm P (assert True ;; c) Q := by
  hoare_nrm_bind' (Hoare_nrm_assert P True trivial)
  exact h

example (h : Hoare_nrm P c Q) : Hoare_nrm P c (fun a s => Q a s ∧ Q a s) := by
  hoare_nrm_conj
  · exact fun _ hp => hp
  · exact h
  · exact fun _ hp => hp
  · exact h

example (X : Type) (P' : X → S → Prop) (h : ∀ x, Hoare_nrm (P' x) c Q) :
    Hoare_nrm (fun s => ∃ x, P' x s) c Q := by
  hoare_nrm_intros
  exact h _

example (H : Prop) (h : H → Hoare_nrm P c Q) : Hoare_nrm (fun s => P s ∧ H) c Q := by
  stateless_nrm_intros
  exact h (by assumption)

example (H R : Prop) (h : H ∧ R → Hoare_nrm (fun _ => True) c Q) :
    Hoare_nrm (fun _ => H ∧ R) c Q := by
  stateless_nrm_intros
  guard_target =ₛ Hoare_nrm (fun _ => True) c Q
  exact h (by assumption)

example (h : Hoare_nrm P c Q) : Hoare_nrm P (x <- MonadErr.ret () ;; c) Q := by
  hoare_nrm_apply h

example (h : Hoare_nrm P c Q) : Hoare_nrm P c Q := by hoare_nrm_cons_pre h
example (h : Hoare_nrm P c Q) : Hoare_nrm P c Q := by hoare_nrm_cons_post h
example (h : Hoare_nrm P c Q) : Hoare_nrm P c Q := by hoare_nrm_cons h

example (r : Bool) (a : A) :
    Hoare_nrm P (match r with | true => MonadErr.ret a | false => MonadErr.ret a) (fun _ => P) := by
  hoare_nrm_auto

example (r : Bool) (c₁ c₂ : program S A) (h : ∀ d, Hoare_nrm P d Q) :
    Hoare_nrm P (if r then c₁ else c₂) Q := by
  fail_if_success hoare_nrm_step
  hoare_nrm_auto

example (hc : Hoare_nrm P c Q) : Hoare_nrm P (assertS P ;; c) Q := by
  fail_if_success hoare_nrm_auto
  exact Hoare_nrm_assertS_bind_intro _ _ _ _ hc

example : True := by
  fail_if_success hoare_nrm_step
  fail_if_success hoare_nrm_auto
  fail_if_success hoare_nrm_conj
  monad_nrm_equiv
  trivial

#print axioms Hoare_BW_fix_logicv_conj_nerr
#print axioms Hoare_nrm_repeat_break_noin'
#print axioms Hoare_nrm_whileretP
end MonadErrPartialTests
