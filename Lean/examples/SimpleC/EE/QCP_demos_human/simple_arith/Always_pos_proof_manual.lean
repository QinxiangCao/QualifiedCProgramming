import SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal
import AUXLib.NiaCompat

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CommonAssertion SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.QCP_demos_LLM.simple_arith.Apos_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩


theorem proof_of_Always_positive_simple_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_simple_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals unfold Always_pos
  all_goals split_ifs <;> first | rfl | omega | nia

theorem proof_of_Always_positive_simple_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_simple_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  unfold Always_pos
  rw [if_neg PreH3]
  by_cases hd : 0 <= b * b - 4 * a * c
  · have hl : a * c <= Z.quot (b * b) 4 := by
      apply Z.quot_le_lower_bound
      · omega
      · have h : 4 * a * c <= b * b := by omega
        simpa [Int.mul_assoc] using h
    omega
  · rw [if_neg hd, if_pos PreH1]

theorem proof_of_Always_positive_simple_return_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_simple_return_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  unfold Always_pos
  rw [if_neg PreH2]
  by_cases hd : 0 <= b * b - 4 * a * c
  · rw [if_pos hd]
  · have hu : Z.quot (b * b) 4 < a * c := by
      apply Z.quot_lt_upper_bound
      · nia
      · omega
      · nia
    omega

theorem proof_of_Always_positive_simple_return_wit_4_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_simple_return_wit_4_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals unfold Always_pos
  all_goals split_ifs <;> first | rfl | omega | nia

theorem proof_of_Always_positive_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals nia

theorem proof_of_Always_positive_return_wit_1_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals unfold Always_pos
  all_goals split_ifs <;> first | rfl | omega | nia

theorem proof_of_Always_positive_return_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  have hdisc : b*b - 4*a*c < 0 := by
    rcases hd with h | h | h | h
    all_goals subst d
    all_goals rw [PreH6, PreH7] at PreH8
    all_goals rw [PreH7] at PreH3
    all_goals ring_nf at PreH8 ⊢
    all_goals omega
  all_goals unfold Always_pos
  all_goals split_ifs <;> first | rfl | omega | nia

theorem proof_of_Always_positive_return_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hsq := AUXLib.NiaCompat.square_nonneg b
  have hdisc : 0 <= b*b - 4*a*c := by
    have hmul : 4*(a*c) <= 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) PreH1
    simp only [Int.mul_assoc] at *
    omega
  all_goals unfold Always_pos
  all_goals split_ifs <;> first | rfl | omega | nia

theorem proof_of_Always_positive_return_wit_4_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_4_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hd : d = 1 := by omega
  subst d
  rw [PreH6, PreH7] at PreH8
  rw [PreH7] at PreH1
  have hdisc : 0 <= b*b - 4*a*c := by
    ring_nf at PreH8 ⊢
    omega
  all_goals unfold Always_pos
  all_goals split_ifs <;> first | rfl | omega | nia

theorem proof_of_Always_positive_return_wit_5_split_goal_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_5_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  all_goals unfold Always_pos
  all_goals split_ifs <;> first | rfl | omega | nia

theorem proof_of_Always_positive_simple_return_wit_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_simple_return_wit_1 := by
  right
  LLM_pre_process (first | omega | int_auto)
  all_goals first | apply proof_of_Always_positive_simple_return_wit_1_split_goal_1 <;> assumption | entailer_with (apply proof_of_Always_positive_simple_return_wit_1_split_goal_1 <;> assumption)

theorem proof_of_Always_positive_simple_return_wit_2 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_simple_return_wit_2 := by
  right
  LLM_pre_process (first | omega | int_auto)
  all_goals first | apply proof_of_Always_positive_simple_return_wit_2_split_goal_1 <;> assumption | entailer_with (apply proof_of_Always_positive_simple_return_wit_2_split_goal_1 <;> assumption)

theorem proof_of_Always_positive_simple_return_wit_3 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_simple_return_wit_3 := by
  right
  LLM_pre_process (first | omega | int_auto)
  all_goals first | apply proof_of_Always_positive_simple_return_wit_3_split_goal_1 <;> assumption | entailer_with (apply proof_of_Always_positive_simple_return_wit_3_split_goal_1 <;> assumption)

theorem proof_of_Always_positive_simple_return_wit_4 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_simple_return_wit_4 := by
  right
  LLM_pre_process (first | omega | int_auto)
  all_goals first | apply proof_of_Always_positive_simple_return_wit_4_split_goal_1 <;> assumption | entailer_with (apply proof_of_Always_positive_simple_return_wit_4_split_goal_1 <;> assumption)

theorem proof_of_Always_positive_entail_wit_2 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_entail_wit_2 := by
  right
  LLM_pre_process (first | omega | int_auto)
  all_goals first | apply proof_of_Always_positive_entail_wit_2_split_goal_1 <;> assumption | entailer_with (apply proof_of_Always_positive_entail_wit_2_split_goal_1 <;> assumption)

theorem proof_of_Always_positive_return_wit_1 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_1 := by
  right
  LLM_pre_process (first | omega | int_auto)
  entailer_with (exact proof_of_Always_positive_return_wit_1_split_goal_1 a b c d delta0 delta2 delta1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16)

theorem proof_of_Always_positive_return_wit_2 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_2 := by
  right
  LLM_pre_process (first | omega | int_auto)
  entailer_with (exact proof_of_Always_positive_return_wit_2_split_goal_1 a b c d delta0 delta2 delta1 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16)

theorem proof_of_Always_positive_return_wit_3 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_3 := by
  right
  LLM_pre_process (first | omega | int_auto)
  all_goals first | apply proof_of_Always_positive_return_wit_3_split_goal_1 <;> assumption | entailer_with (apply proof_of_Always_positive_return_wit_3_split_goal_1 <;> assumption)

theorem proof_of_Always_positive_return_wit_4 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_4 := by
  right
  LLM_pre_process (first | omega | int_auto)
  all_goals first | apply proof_of_Always_positive_return_wit_4_split_goal_1 <;> assumption | entailer_with (apply proof_of_Always_positive_return_wit_4_split_goal_1 <;> assumption)

theorem proof_of_Always_positive_return_wit_5 : SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_goal.Always_positive_return_wit_5 := by
  right
  LLM_pre_process (first | omega | int_auto)
  all_goals first | apply proof_of_Always_positive_return_wit_5_split_goal_1 <;> assumption | entailer_with (apply proof_of_Always_positive_return_wit_5_split_goal_1 <;> assumption)

end SimpleC.EE.QCP_demos_human.simple_arith.Always_pos_proof_manual
