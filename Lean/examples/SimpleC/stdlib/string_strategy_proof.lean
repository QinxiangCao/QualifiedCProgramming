import SimpleC.stdlib.string_strategy_goal

set_option linter.unusedVariables false

namespace SimpleC.stdlib.string_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance stringStrategyProofSacContext : SacContext := { CRules := naive_C_Rules }


theorem string_strategy1_correctness : SimpleC.stdlib.string_strategy_goal.string_strategy1 := by
  unfold SimpleC.stdlib.string_strategy_goal.string_strategy1
  simp only [SimpleC.stdlib.string_lib.store_string]
  pre_process_default
  all_goals entailer!

theorem string_strategy2_correctness : SimpleC.stdlib.string_strategy_goal.string_strategy2 := by
  unfold SimpleC.stdlib.string_strategy_goal.string_strategy2
  simp only [SimpleC.stdlib.string_lib.store_string]
  pre_process_default
  all_goals entailer!

end SimpleC.stdlib.string_strategy_proof
