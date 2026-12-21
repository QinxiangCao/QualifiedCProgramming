import SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.branch_destruct_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.branch_destruct_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_example_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_2_Less [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_safety_wit_2_Less (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_3_Less25 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_safety_wit_3_Less25 (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_4_Less50 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_safety_wit_4_Less50 (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_5_Eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_safety_wit_5_Eq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_6_Greater [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_safety_wit_6_Greater (programVariables := programVariables) := by
  sorry

theorem proof_of_example_return_wit_1_Less25 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_return_wit_1_Less25 (programVariables := programVariables) := by
  sorry

theorem proof_of_example_return_wit_2_Less50 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_return_wit_2_Less50 (programVariables := programVariables) := by
  sorry

theorem proof_of_example_return_wit_3_Eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_return_wit_3_Eq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_return_wit_4_Greater [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.branch_destruct_goal.example_return_wit_4_Greater (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_tutorial.branch_destruct_proof_auto
