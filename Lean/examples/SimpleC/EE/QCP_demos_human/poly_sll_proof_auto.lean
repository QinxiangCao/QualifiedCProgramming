import SimpleC.EE.QCP_demos_human.poly_sll_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.poly_sll_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_human.poly_sll_goal.poly_sll_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_reverse_safety_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.poly_sll_goal.reverse_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.poly_sll_goal.reverse_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_reverse_which_implies_wit_1 [programVariables : CEnv] : SimpleC.EE.QCP_demos_human.poly_sll_goal.reverse_which_implies_wit_1 (programVariables := programVariables) := by
  sorry


end SimpleC.EE.QCP_demos_human.poly_sll_proof_auto
