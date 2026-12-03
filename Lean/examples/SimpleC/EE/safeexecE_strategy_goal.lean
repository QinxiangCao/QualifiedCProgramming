import SimpleC.SL.SeparationLogic
import MonadLib.MonadErr.monadesafe_lib

namespace SimpleC.EE

open MonadLib
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance safeexecEStrategyGoalSacContext : SacContext := ⟨naive_C_Rules⟩

def safeexecE_strategy1 : Prop :=
  forall (Sigma A : Type) (c : MonadErr.M Sigma A) (X : A -> Sigma -> Prop)
      (P : Sigma -> Prop),
    TT && “ safeExec P c X ” && emp |--
      (TT && emp) **
        (ALL B : Type, ALL c2 : MonadErr.M Sigma B,
          ALL X2 : (B -> Sigma -> Prop), ALL P2 : (Sigma -> Prop),
            (TT && “ safeExec P2 c2 X2 ” && emp) -*
              (TT && “ safeExec P c X ” &&
                “ safeExec P2 c2 X2 ” && emp))

structure safeexecE_Strategy_Correct : Type where
  safeexecE_strategy1_correctness : safeexecE_strategy1

end SimpleC.EE
