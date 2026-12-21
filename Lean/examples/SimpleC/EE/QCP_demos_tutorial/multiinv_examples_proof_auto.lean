import SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.multiinv_examples_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.multiinv_examples_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_example_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_2_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_2_neq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_3_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_3_neq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_4_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_4_neq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_5_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_5_neq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_6_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_6_neq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_7_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_7_neq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_8_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_8_neq (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_example_safety_wit_9_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_9_neq (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_example_safety_wit_10_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_10_neq (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_example_safety_wit_11_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_11_eq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_12_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_12_eq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_13_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_13_eq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_safety_wit_14_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_14_eq (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_example_safety_wit_15_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_15_eq (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_example_safety_wit_16_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_16_eq (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_example_safety_wit_17_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_17_eq (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_example_safety_wit_18_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_safety_wit_18_eq (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_example_entail_wit_1_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_entail_wit_1_neq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_entail_wit_2_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_entail_wit_2_neq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_entail_wit_3_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_entail_wit_3_eq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_entail_wit_4_neq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_entail_wit_4_neq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_entail_wit_5_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_entail_wit_5_eq (programVariables := programVariables) := by
  sorry

theorem proof_of_example_return_wit_1_eq [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.example_return_wit_1_eq (programVariables := programVariables) := by
  sorry

theorem proof_of_unmatched_safety_wit_1_skip [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.unmatched_safety_wit_1_skip (programVariables := programVariables) := by
  sorry

theorem proof_of_unmatched_safety_wit_2_skip [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.unmatched_safety_wit_2_skip (programVariables := programVariables) := by
  sorry

theorem proof_of_unmatched_safety_wit_3_enter [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.unmatched_safety_wit_3_enter (programVariables := programVariables) := by
  sorry

theorem proof_of_unmatched_safety_wit_4_enter [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.unmatched_safety_wit_4_enter (programVariables := programVariables) := by
  sorry

theorem proof_of_unmatched_safety_wit_5_enter [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.unmatched_safety_wit_5_enter (programVariables := programVariables) := by
  sorry

theorem proof_of_unmatched_safety_wit_6_skip [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.unmatched_safety_wit_6_skip (programVariables := programVariables) := by
  sorry

theorem proof_of_unmatched_entail_wit_1_enter [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.unmatched_entail_wit_1_enter (programVariables := programVariables) := by
  sorry

theorem proof_of_unmatched_return_wit_1_skip [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.unmatched_return_wit_1_skip (programVariables := programVariables) := by
  sorry

theorem proof_of_unmatched_return_wit_2_enter [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.multiinv_examples_goal.unmatched_return_wit_2_enter (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_tutorial.multiinv_examples_proof_auto
