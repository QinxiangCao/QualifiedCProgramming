import SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_human.simple_arith.gcd_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000


example : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    have hg : Zgcd y (Z.rem x y) = Zgcd x y := by
      change Z.gcd y (Z.rem x y) = Z.gcd x y
      rw [Z.gcd_comm y, Z.gcd_rem x y PreH2, Z.gcd_comm y]
    first | omega | entailer_with (omega)

example : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    have hg : Zgcd x 0 = Zabs x := Z.gcd_0_r x
    first | omega | entailer_with (omega)

example : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_partial_solve_wit_2_pure_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    have hylo : (-2147483648 : Int) < y := by assumption
    have hyhi : y ≤ (2147483647 : Int) := by assumption
    have habs : Z.abs y ≤ (2147483647 : Int) := by
      by_cases hy : 0 ≤ y
      · rw [(Z.abs_eq_iff y).2 hy]
        omega
      · have h : Z.abs y = -y := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [h]
        omega
    have hrem := (Z.abs_lt_iff (Z.rem x y) (Z.abs y)).1 (Z.rem_bound_abs x y (by assumption))
    entailer_with (change (-2147483648 : Int) < _; omega)


theorem proof_of_gcd_return_wit_1 : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_return_wit_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    have hg : Zgcd y (Z.rem x y) = Zgcd x y := by
      change Z.gcd y (Z.rem x y) = Z.gcd x y
      rw [Z.gcd_comm y, Z.gcd_rem x y PreH2, Z.gcd_comm y]
    first | omega | entailer_with (omega)

theorem proof_of_gcd_return_wit_2 : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_return_wit_2 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    have hg : Zgcd x 0 = Zabs x := Z.gcd_0_r x
    first | omega | entailer_with (omega)

theorem proof_of_gcd_partial_solve_wit_2_pure : SimpleC.EE.QCP_demos_human.simple_arith.gcd_goal.gcd_partial_solve_wit_2_pure := by
  LLM_pre_process (first | omega | int_auto)
  all_goals
    have hylo : (-2147483648 : Int) < y := by assumption
    have hyhi : y ≤ (2147483647 : Int) := by assumption
    have habs : Z.abs y ≤ (2147483647 : Int) := by
      by_cases hy : 0 ≤ y
      · rw [(Z.abs_eq_iff y).2 hy]
        omega
      · have h : Z.abs y = -y := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [h]
        omega
    have hrem := (Z.abs_lt_iff (Z.rem x y) (Z.abs y)).1 (Z.rem_bound_abs x y (by assumption))
    entailer_with (change (-2147483648 : Int) < _; omega)


end SimpleC.EE.QCP_demos_human.simple_arith.gcd_proof_manual
