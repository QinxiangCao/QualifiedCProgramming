import SimpleC.EE.eval_strategy_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE

open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance evalStrategyProofSacContext : SacContext := ⟨naive_C_Rules⟩

variable [SimpleC.SL.CNotation.CEnv]

theorem eval_strategy0_correctness : eval_strategy0 := by
  pre_process_default
  Intros
  subst_vars
  entailer!

theorem eval_strategy1_correctness : eval_strategy1 := by
  pre_process_default
  Intros
  subst_vars
  entailer!

def eval_Strategy_Correctness : eval_Strategy_Correct where
  eval_strategy0_correctness := SimpleC.EE.eval_strategy0_correctness
  eval_strategy1_correctness := SimpleC.EE.eval_strategy1_correctness

end SimpleC.EE
