import SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.swap_simple5_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal.swap_simple5_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_swap_int_pair_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal.swap_int_pair_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_int_pair_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal.swap_int_pair_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_int_pair_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal.swap_int_pair_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_int_pair2_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal.swap_int_pair2_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_int_pair2_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal.swap_int_pair2_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_int_pair2_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal.swap_int_pair2_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_int_pair2_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal.swap_int_pair2_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_int_pair2_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple5_goal.swap_int_pair2_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_tutorial.swap_simple5_proof_auto
