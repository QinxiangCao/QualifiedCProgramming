import SimpleC.SL.SeparationLogic
import MonadLib.StateRelMonad.safeexec_lib

namespace SimpleC.EE

open MonadLib.StateRelMonad
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance safeexecStrategyGoalSacContext : SacContext := ⟨naive_C_Rules⟩

def safeexec_strategy1 : Prop :=
  forall (Sigma A : Type) (c : M Sigma A) (X : A -> Sigma -> Prop)
      (P : Sigma -> Prop),
    TT && “ safeExec P c X ” && emp |--
      (TT && emp) **
        (ALL B : Type, ALL c2 : M Sigma B,
          ALL X2 : (B -> Sigma -> Prop), ALL P2 : (Sigma -> Prop),
            (TT && “ safeExec P2 c2 X2 ” && emp) -*
              (TT && “ safeExec P c X ” &&
                “ safeExec P2 c2 X2 ” && emp))

structure safeexec_Strategy_Correct : Type where
  safeexec_strategy1_correctness : safeexec_strategy1

end SimpleC.EE
