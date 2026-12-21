import SimpleC.stdlib.glibc.strstr_tw_bridge_goal

set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.strstr_tw_bridge_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.stdlib.glibc.strstr_tw_bridge_goal.strstr_tw_bridge_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

theorem proof_of_strstr_tw_bridge_return_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.strstr_tw_bridge_goal.strstr_tw_bridge_return_wit_1 (programVariables := programVariables) := by
  sorry

theorem proof_of_strstr_tw_bridge_partial_solve_wit_1 [programVariables : CEnv] : SimpleC.stdlib.glibc.strstr_tw_bridge_goal.strstr_tw_bridge_partial_solve_wit_1 (programVariables := programVariables) := by
  sorry


end SimpleC.stdlib.glibc.strstr_tw_bridge_proof_auto
