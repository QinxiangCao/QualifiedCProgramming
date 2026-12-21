import SimpleC.EE.QCP_demos_tutorial.func_ptr_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.func_ptr_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.func_ptr_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_inc_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.inc_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_inc_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.inc_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_inc_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.inc_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_apply_twice_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.apply_twice_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_apply_twice_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.apply_twice_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_apply_twice_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.apply_twice_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_add_two_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.add_two_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_add_two_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.add_two_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_inc_cell_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.inc_cell_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_inc_cell_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.inc_cell_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_inc_cell_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.inc_cell_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_apply_twice_cell_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.apply_twice_cell_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_apply_twice_cell_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.apply_twice_cell_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_apply_twice_cell_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.apply_twice_cell_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_add_two_cell_framed_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.add_two_cell_framed_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_add_two_cell_framed_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.func_ptr_goal.add_two_cell_framed_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_tutorial.func_ptr_proof_auto
