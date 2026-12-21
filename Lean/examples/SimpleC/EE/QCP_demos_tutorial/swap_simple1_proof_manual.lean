import SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.swap_simple1_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000


example : SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal.swap_int_pair_entail_wit_1_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal.swap_int_pair_entail_wit_1_split_goal_spatial
  simp only [store_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))

example : SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal.swap_int_pair_return_wit_1_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal.swap_int_pair_return_wit_1_split_goal_spatial
  simp only [store_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))


theorem proof_of_swap_int_pair_entail_wit_1 : SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal.swap_int_pair_entail_wit_1 := by
  unfold SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal.swap_int_pair_entail_wit_1
  simp only [store_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))

theorem proof_of_swap_int_pair_return_wit_1 : SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal.swap_int_pair_return_wit_1 := by
  unfold SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal.swap_int_pair_return_wit_1
  simp only [store_int_pair]
  LLM_pre_process (omega)
  all_goals (entailer_with (omega))


end SimpleC.EE.QCP_demos_tutorial.swap_simple1_proof_manual
