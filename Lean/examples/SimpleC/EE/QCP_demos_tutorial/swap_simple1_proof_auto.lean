import SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.swap_simple1_proof_auto

open SimpleC.SL.CNotation SimpleC.SL.SeparationLogic SimpleC.SL.CommonAssertion

local instance : SacContext := SimpleC.EE.QCP_demos_tutorial.swap_simple1_goal.swap_simple1_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩


end SimpleC.EE.QCP_demos_tutorial.swap_simple1_proof_auto
