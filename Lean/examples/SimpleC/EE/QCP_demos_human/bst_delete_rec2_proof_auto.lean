import SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.bst_delete_rec2_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.bst_delete_rec2_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_get_pre_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_get_pre_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_get_pre_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.get_pre_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_delete_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_delete_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_delete_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_delete_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_delete_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_delete_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_delete_partial_solve_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_partial_solve_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_delete_partial_solve_wit_6 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_partial_solve_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_delete_partial_solve_wit_7 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_delete_rec2_goal.delete_partial_solve_wit_7 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.bst_delete_rec2_proof_auto
