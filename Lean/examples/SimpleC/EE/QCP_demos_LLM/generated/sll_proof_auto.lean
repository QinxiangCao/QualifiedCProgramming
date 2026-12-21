import SimpleC.EE.QCP_demos_LLM.generated.sll_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.sll_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_LLM.generated.sll_goal.sll_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_length_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_length_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_safety_wit_3 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_length_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.length_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style1_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style1_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style1_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style1_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style2_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style2_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style2_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style2_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style3_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style3_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_alter_style3_entail_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.reverse_alter_style3_entail_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_entail_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_entail_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_append_long_entail_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_goal.append_long_entail_wit_3 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_LLM.generated.sll_proof_auto
