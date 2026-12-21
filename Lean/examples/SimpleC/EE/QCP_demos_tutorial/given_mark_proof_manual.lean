import SimpleC.EE.QCP_demos_tutorial.given_mark_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.given_mark_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private theorem shift_bounds (t : Int) (hlo : 0 < t) (hhi : t < 10) :
    8 ≤ Z.shiftl 1 (t + 2) ∧ Z.shiftl 1 (t + 2) ≤ 2048 := by
  have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


example : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_from_of_two_marked_calls_safety_wit_1_split_goal_1 := by
  LLM_pre_process (omega)
  have hfirst := shift_bounds first_t (by omega) (by omega)
  have hsecond := shift_bounds second_t (by omega) (by omega)
  entailer_with (omega)

example : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_from_of_two_marked_calls_safety_wit_1_split_goal_2 := by
  LLM_pre_process (omega)
  have hfirst := shift_bounds first_t (by omega) (by omega)
  have hsecond := shift_bounds second_t (by omega) (by omega)
  entailer_with (omega)


theorem proof_of_bounded_power_of_two_return_wit_1 : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.bounded_power_of_two_return_wit_1 := by
  LLM_pre_process (omega)
  Exists (3 : Int)
  entailer_with (first | omega | decide)

theorem proof_of_given_of_marked_call_entail_wit_2 : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_of_marked_call_entail_wit_2 := by
  LLM_pre_process (omega)
  Exists (t + 2)
  entailer_with (omega)

theorem proof_of_given_of_marked_call_return_wit_1 : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_of_marked_call_return_wit_1 := by
  LLM_pre_process (omega)
  Exists u
  entailer_with (omega)

theorem proof_of_given_from_of_two_marked_calls_safety_wit_1 : SimpleC.EE.QCP_demos_tutorial.given_mark_goal.given_from_of_two_marked_calls_safety_wit_1 := by
  LLM_pre_process (omega)
  have hfirst := shift_bounds first_t (by omega) (by omega)
  have hsecond := shift_bounds second_t (by omega) (by omega)
  entailer_with (omega)


end SimpleC.EE.QCP_demos_tutorial.given_mark_proof_manual
