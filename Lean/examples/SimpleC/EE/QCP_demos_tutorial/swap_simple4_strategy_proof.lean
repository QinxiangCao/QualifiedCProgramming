import SimpleC.EE.QCP_demos_tutorial.swap_simple4_strategy_goal

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace SimpleC.EE.QCP_demos_tutorial.swap_simple4_strategy_proof

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC

local instance swap_simple4StrategyProofSacContext : SacContext := { CRules := naive_C_Rules }


theorem swap_simple4_strategy0_correctness : SimpleC.EE.QCP_demos_tutorial.swap_simple4_strategy_goal.swap_simple4_strategy0 := by
  unfold SimpleC.EE.QCP_demos_tutorial.swap_simple4_strategy_goal.swap_simple4_strategy0
  simp only [store_int_pair]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))

theorem swap_simple4_strategy1_correctness : SimpleC.EE.QCP_demos_tutorial.swap_simple4_strategy_goal.swap_simple4_strategy1 := by
  unfold SimpleC.EE.QCP_demos_tutorial.swap_simple4_strategy_goal.swap_simple4_strategy1
  simp only [store_int_pair]
  pre_process_default
  all_goals (pureIntros; subst_vars; try cancel; try entailer_with (omega); try exact naive_C_Rules.poly_store_poly_undef_store _ _ _)
  all_goals (wand_elim; pureIntros; subst_vars; entailer_with (omega))

end SimpleC.EE.QCP_demos_tutorial.swap_simple4_strategy_proof
