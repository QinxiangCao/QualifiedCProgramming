import SimpleC.EE.QCP_demos_human.sll_split_while_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_split_while_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.sll_split_while_goal.sll_split_while_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_split_while_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_while_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_while_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_while_entail_wit_2_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_entail_wit_2_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_while_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_while_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_while_partial_solve_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_partial_solve_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_while_partial_solve_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_partial_solve_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_while_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_split_while_which_implies_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_split_while_goal.split_while_which_implies_wit_3 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.sll_split_while_proof_auto
