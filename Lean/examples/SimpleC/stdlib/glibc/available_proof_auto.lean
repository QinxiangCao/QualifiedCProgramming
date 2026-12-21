import SimpleC.stdlib.glibc.available_goal

set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.available_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.stdlib.glibc.available_goal.available_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_available_safety_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.available_goal.available_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_available_safety_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.available_goal.available_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_available_return_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.available_goal.available_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_available_return_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.available_goal.available_return_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_available_return_wit_3 [programVariables : CEnv] : SimpleC.stdlib.glibc.available_goal.available_return_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_available_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.available_goal.available_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry


end SimpleC.stdlib.glibc.available_proof_auto
