import SimpleC.EE.safeexecE_strategy_goal

namespace SimpleC.EE

open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance safeexecEStrategyProofSacContext : SacContext := ⟨naive_C_Rules⟩

theorem safeexecE_strategy1_correctness : safeexecE_strategy1 := by
  pre_process_default

def safeexecE_Strategy_Correctness : safeexecE_Strategy_Correct where
  safeexecE_strategy1_correctness := SimpleC.EE.safeexecE_strategy1_correctness

end SimpleC.EE
