import SimpleC.stdlib.glibc.memmove_goal

set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.memmove_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.stdlib.glibc.memmove_goal.memmove_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.LittleEndian⟩

theorem proof_of_memmove_safety_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_goal.memmove_safety_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_memmove_safety_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_goal.memmove_safety_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_memmove_safety_wit_3 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_goal.memmove_safety_wit_3 (programVariables := programVariables) := by
  sorry

theorem proof_of_memmove_return_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_goal.memmove_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_memmove_return_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_goal.memmove_return_wit_2 (programVariables := programVariables) := by
  sorry

theorem proof_of_memmove_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_goal.memmove_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_memmove_partial_solve_wit_2 [programVariables : CEnv] : SimpleC.stdlib.glibc.memmove_goal.memmove_partial_solve_wit_2 (programVariables := programVariables) := by
  sorry


end SimpleC.stdlib.glibc.memmove_proof_auto
