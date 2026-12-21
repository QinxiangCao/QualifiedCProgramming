import SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal

set_option linter.unusedVariables false

namespace SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_proof

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal.strstr_rel_cleanup_strategy_goalSacContext
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch64⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩


theorem strstr_rel_cleanup_strategy1_correctness [programVariables : CEnv] : SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal.strstr_rel_cleanup_strategy1 (programVariables := programVariables) := by
  sorry

theorem strstr_rel_cleanup_strategy2_correctness [programVariables : CEnv] : SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal.strstr_rel_cleanup_strategy2 (programVariables := programVariables) := by
  sorry

end SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_proof
