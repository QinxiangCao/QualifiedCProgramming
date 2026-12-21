import SimpleC.EE.QCP_demos_human.simple_arith.max3_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.simple_arith.max3_goal.max3_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_max3_return_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.max3_goal.max3_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_max3_return_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.max3_goal.max3_return_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_max3_return_wit_3 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.max3_goal.max3_return_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_max3_return_wit_4 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.max3_goal.max3_return_wit_4 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.simple_arith.max3_proof_auto
