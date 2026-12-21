import SimpleC.EE.QCP_demos_human.simple_arith.add_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_add_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_add_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_add_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.slow_add_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_add_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.slow_add_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_add_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.slow_add_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_add_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.slow_add_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_add_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.slow_add_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_add_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.slow_add_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_add_entail_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.slow_add_entail_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_slow_add_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.slow_add_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_add1_1_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add1_1_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_add1_1_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add1_1_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_add1_1_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add1_1_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_add1_2_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add1_2_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_add1_2_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add1_2_safety_wit_2 (programVariables := programVariables) := by
  LLM_pre_process (first | omega | decide)

theorem proof_of_add1_2_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add1_2_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_add1_3_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add1_3_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_add1_3_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add1_3_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_add1_3_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.add_goal.add1_3_return_wit_1 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.simple_arith.add_proof_auto
