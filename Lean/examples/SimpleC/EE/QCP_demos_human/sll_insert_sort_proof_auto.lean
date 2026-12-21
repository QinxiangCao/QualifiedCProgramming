import SimpleC.EE.QCP_demos_human.sll_insert_sort_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_insert_sort_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.sll_insert_sort_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_insertion_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_sort_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_sort_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_sort_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_sort_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_sort_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_sort_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_sort_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_sort_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_insertion_sort_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_insert_sort_goal.insertion_sort_which_implies_wit_1 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.sll_insert_sort_proof_auto
