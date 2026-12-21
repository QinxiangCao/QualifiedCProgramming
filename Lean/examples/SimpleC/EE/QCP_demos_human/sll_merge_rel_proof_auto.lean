import SimpleC.EE.QCP_demos_human.sll_merge_rel_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_merge_rel_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.sll_merge_rel_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_merge_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_which_implies_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_which_implies_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_rec_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_rec_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_rec_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_rec_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_rec_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.split_rec_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_partial_solve_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_partial_solve_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_partial_solve_wit_6 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_partial_solve_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort_which_implies_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort_which_implies_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_partial_solve_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_partial_solve_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_partial_solve_wit_6 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_partial_solve_wit_6 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_partial_solve_wit_7 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_partial_solve_wit_7 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_partial_solve_wit_8 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_partial_solve_wit_8 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_merge_sort3_which_implies_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_merge_rel_goal.merge_sort3_which_implies_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.sll_merge_rel_proof_auto
