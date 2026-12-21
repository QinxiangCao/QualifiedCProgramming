import SimpleC.stdlib.glibc.memmove_bytes_goal

set_option linter.unusedVariables false

namespace SimpleC.stdlib.glibc.memmove_bytes_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.stdlib.glibc.memmove_bytes_goal.memmove_bytes_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.LittleEndian⟩


end SimpleC.stdlib.glibc.memmove_bytes_proof_auto
