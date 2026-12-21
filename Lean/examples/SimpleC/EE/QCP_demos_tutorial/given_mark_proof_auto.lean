import SimpleC.EE.QCP_demos_tutorial.given_mark_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.given_mark_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_mark_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_bounded_power_of_two_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.bounded_power_of_two_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_given_of_marked_call_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_of_marked_call_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_given_of_marked_call_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_of_marked_call_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_given_of_marked_call_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_of_marked_call_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_given_of_marked_call_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_of_marked_call_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_given_from_of_two_marked_calls_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_from_of_two_marked_calls_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_given_from_of_two_marked_calls_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_from_of_two_marked_calls_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_given_from_of_two_marked_calls_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_from_of_two_marked_calls_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_given_from_of_two_marked_calls_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_from_of_two_marked_calls_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_given_from_of_two_marked_calls_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_from_of_two_marked_calls_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_tutorial.given_mark_proof_auto
