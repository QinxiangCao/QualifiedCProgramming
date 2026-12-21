import SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.gcd_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_gcd_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_gcd_safety_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_gcd_entail_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_entail_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_gcd_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_gcd_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.simple_arith.gcd_proof_auto
