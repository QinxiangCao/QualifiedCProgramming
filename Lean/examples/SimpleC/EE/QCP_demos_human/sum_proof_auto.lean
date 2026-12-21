import SimpleC.EE.QCP_demos_human.sum_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sum_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.sum_goal.sum_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_arr_sum_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_safety_wit_5 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_arr_sum_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_do_while_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_do_while_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_do_while_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_do_while_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_do_while_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_do_while_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_do_while_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_do_while_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_do_while_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_do_while_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_do_while_safety_wit_6 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_do_while_safety_wit_6 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_arr_sum_do_while_safety_wit_7 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_do_while_safety_wit_7 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_arr_sum_do_while_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_do_while_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_do_while_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_do_while_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_for_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_for_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_for_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_for_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_for_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_for_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_for_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_for_safety_wit_5 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_arr_sum_for_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_for_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_which_implies_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_which_implies_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_which_implies_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_which_implies_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_which_implies_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_which_implies_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_which_implies_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_which_implies_safety_wit_5 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_arr_sum_which_implies_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_which_implies_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_which_implies_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_which_implies_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_which_implies_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_which_implies_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_which_implies_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_which_implies_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_update_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_update_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_update_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_update_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_update_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_update_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_update_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_update_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_update_safety_wit_6 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_update_safety_wit_6 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_arr_sum_update_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_update_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_update_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_update_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_update_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_update_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_pointer_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_pointer_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_pointer_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_pointer_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_pointer_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_pointer_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_pointer_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_pointer_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_arr_sum_pointer_safety_wit_6 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_pointer_safety_wit_6 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_arr_sum_pointer_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sum_goal.arr_sum_pointer_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.sum_proof_auto
