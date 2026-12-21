import SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_div_test_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_div_test_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_div_test_safety_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_div_test_safety_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_safety_wit_4 (programVariables := programVariables) := by
  sorry

theorem proof_of_div_test_safety_wit_5 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_safety_wit_5 (programVariables := programVariables) := by
  sorry

theorem proof_of_div_test_safety_wit_6 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.div_test_goal.div_test_safety_wit_6 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.simple_arith.div_test_proof_auto
