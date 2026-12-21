import SimpleC.EE.QCP_demos_human.bst_fp_insert_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.bst_fp_insert_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.bst_fp_insert_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_insert_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_insert_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_insert_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_insert_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_insert_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_insert_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_insert_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.bst_fp_insert_goal.insert_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.bst_fp_insert_proof_auto
