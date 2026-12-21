import SimpleC.EE.QCP_demos_human.sll_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.sll_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.sll_goal.sll_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_length_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.length_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_length_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.length_safety_wit_3 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_length_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.length_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_length_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.length_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style1_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style1_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style1_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style1_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style1_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style1_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style2_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style2_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style2_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style2_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style2_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style2_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style3_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style3_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style3_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style3_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style3_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.reverse_alter_style3_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_which_implies_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_which_implies_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_long_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_long_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_long_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_long_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_long_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_long_which_implies_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_which_implies_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_long_which_implies_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_2p_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.sll_goal.append_2p_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.sll_proof_auto
