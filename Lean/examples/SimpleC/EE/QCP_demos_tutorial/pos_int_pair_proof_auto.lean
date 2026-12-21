import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.pos_int_pair_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.pos_int_pair_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_diffx1_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx1_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_diffx1_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx1_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_diffx1_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx1_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_diffx1_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx1_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_diffx1_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx1_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_diffx2_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx2_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_diffx2_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx2_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_diffx2_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx2_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_diffx2_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx2_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_diffx2_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.diffx2_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_getx_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.getx_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_getx_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.getx_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_sub_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_sub_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_3 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_slow_sub_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_safety_wit_5 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_slow_sub_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_sub_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_sub_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_sub_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_sub_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_sub_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_sub_partial_solve_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.slow_sub_partial_solve_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.swap_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.swap_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.swap_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap2_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.swap2_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap2_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.swap2_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap2_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.swap2_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap2_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.swap2_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap2_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.swap2_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_swap2_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.pos_int_pair_goal.swap2_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_tutorial.pos_int_pair_proof_auto
