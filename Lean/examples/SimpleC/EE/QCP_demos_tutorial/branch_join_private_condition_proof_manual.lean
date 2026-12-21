import SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private theorem step_even (x : Int) (hx : 0 ≤ x) (h : Z.rem x 2 = 0) :
    Z.quot x 2 = branch_join_private_condition_lib.step x := by
  have hm : x % 2 = 0 := by
    simpa only [Z.rem, Int.tmod_eq_emod_of_nonneg hx] using h
  simp only [branch_join_private_condition_lib.step, hm, if_pos]
  exact Int.tdiv_eq_ediv_of_nonneg hx

private theorem step_odd (x : Int) (hx : 0 ≤ x) (h : Z.rem x 2 ≠ 0) :
    3 * x + 1 = branch_join_private_condition_lib.step x := by
  have hm : x % 2 ≠ 0 := by
    simpa only [Z.rem, Int.tmod_eq_emod_of_nonneg hx] using h
  simp only [branch_join_private_condition_lib.step, if_neg hm]


example : SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_goal.f_entail_wit_1_1_split_goal_1 := by
  LLM_pre_process (omega)
  exact step_even x (by omega) PreH1

example : SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_goal.f_entail_wit_1_2_split_goal_1 := by
  LLM_pre_process (omega)
  exact step_odd x (by omega) PreH1


theorem proof_of_f_entail_wit_1_1 : SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_goal.f_entail_wit_1_1 := by
  LLM_pre_process (omega)
  have hs := step_even x (by omega) PreH1
  rw [← hs]
  entailer_with (omega)

theorem proof_of_f_entail_wit_1_2 : SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_goal.f_entail_wit_1_2 := by
  LLM_pre_process (omega)
  have hs := step_odd x (by omega) PreH1
  rw [← hs]
  entailer_with (omega)


end SimpleC.EE.QCP_demos_tutorial.branch_join_private_condition_proof_manual
