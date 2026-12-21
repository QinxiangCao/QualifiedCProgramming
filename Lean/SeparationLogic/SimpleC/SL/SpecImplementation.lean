import SimpleC.SL.FunAssertion
import SimpleC.SL.CNotation

namespace SimpleC.SL.SeparationLogic

/-- A private spec is selected by the environment, C function and contract,
    not by its type alone. -/
class SpecImplementation (env : SimpleC.SL.CNotation.CEnv)
    (fn contract : String) (S : Type) where
  implementation_spec : S

namespace SpecBridge

open SimpleC.SL.FunAssertion SimpleC.SL.Mem MonadLib

theorem strengthen {A : Type} {P P' : Assertion} {c : program mem A}
    {Q : A → Assertion} {st : model} (h : derivable1 P P')
    (hc : HoareExpr P' c Q st) : HoareExpr P c Q st :=
  HoareExpr_monotone h (fun _ _ hq => hq) st hc

theorem choose {A B : Type} {P : B → Assertion} {c : program mem A}
    {Q : A → Assertion} {st : model}
    (h : ∀ b, HoareExpr (P b) c Q st) : HoareExpr (exp P) c Q st :=
  (HoareExpr_exists P c Q).2 st h

theorem discharge {A : Type} {P : Assertion} {c : program mem A}
    {Q Q' : A → Assertion} {st : model} (h : HoareExpr P c Q st) :
    HoareExpr (sepcon P (allp (fun r => wand (Q r) (Q' r)))) c Q' st := by
  have post : ∀ r, derivable1
      (sepcon (Q r) (allp (fun a => wand (Q a) (Q' a)))) (Q' r) := by
    rintro r st ⟨l, rr, hj, hq, hw⟩
    exact hw r l st (PrimitiveRules.join_comm _ _ _ hj) hq
  exact HoareExpr_monotone (fun _ hp => hp) post st
    (frame_rule_sound c P Q _ st h)

end SpecBridge
end SimpleC.SL.SeparationLogic
