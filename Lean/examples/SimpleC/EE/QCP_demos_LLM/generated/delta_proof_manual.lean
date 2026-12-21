import SimpleC.EE.QCP_demos_LLM.generated.delta_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.generated.delta_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000


example : SimpleC.EE.QCP_demos_LLM.generated.delta_goal.delta_return_wit_1_split_goal_1 := by
  LLM_pre_process (omega)
  all_goals
    have h := (Z.abs_eq_iff (x-y)).2 (by omega)
    first | omega | entailer_with (omega)

example : SimpleC.EE.QCP_demos_LLM.generated.delta_goal.delta_return_wit_2_split_goal_1 := by
  LLM_pre_process (omega)
  all_goals
    have h := Int.ofNat_natAbs_of_nonpos (show x-y ≤ 0 by omega)
    have habs : Zabs (x-y) = -(x-y) := h
    simp only [habs]
    first | omega | entailer_with (omega)


theorem proof_of_delta_return_wit_1 : SimpleC.EE.QCP_demos_LLM.generated.delta_goal.delta_return_wit_1 := by
  LLM_pre_process (omega)
  all_goals
    have h := (Z.abs_eq_iff (x-y)).2 (by omega)
    first | omega | entailer_with (omega)

theorem proof_of_delta_return_wit_2 : SimpleC.EE.QCP_demos_LLM.generated.delta_goal.delta_return_wit_2 := by
  LLM_pre_process (omega)
  all_goals
    have h := Int.ofNat_natAbs_of_nonpos (show x-y ≤ 0 by omega)
    have habs : Zabs (x-y) = -(x-y) := h
    simp only [habs]
    first | omega | entailer_with (omega)


end SimpleC.EE.QCP_demos_LLM.generated.delta_proof_manual
