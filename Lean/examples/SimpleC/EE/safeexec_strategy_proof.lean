import SimpleC.EE.safeexec_strategy_goal

namespace SimpleC.EE

open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance safeexecStrategyProofSacContext : SacContext := ⟨naive_C_Rules⟩

theorem safeexec_strategy1_correctness : safeexec_strategy1 := by
  pre_process_default

def safeexec_Strategy_Correctness : safeexec_Strategy_Correct where
  safeexec_strategy1_correctness := SimpleC.EE.safeexec_strategy1_correctness

end SimpleC.EE
