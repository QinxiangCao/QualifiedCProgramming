import SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal

set_option linter.unusedVariables false

namespace SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_proof

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance strstr_rel_cleanupStrategyProofSacContext : SacContext := { CRules := naive_C_Rules }


theorem strstr_rel_cleanup_strategy1_correctness : SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal.strstr_rel_cleanup_strategy1 := by
  sorry

theorem strstr_rel_cleanup_strategy2_correctness : SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal.strstr_rel_cleanup_strategy2 := by
  sorry

end SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_proof
