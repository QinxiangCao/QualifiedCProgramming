import SimpleC.EE.QCP_demos_LLM.IntArray2D_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.IntArray2D_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.IntArray = naive_C_Rules.IntArray := rfl
private theorem array2_context_eq : proofRules.IntArray2 = naive_C_Rules.IntArray2 := rfl

private theorem quot_bounds (s c : Int) (hs : 0 < s) (hc : 0 < c) :
    0 <= Z.quot (s-1) c ∧ Z.quot (s-1) c <= s-1 := by
  constructor
  · exact Z.quot_pos _ _ (by omega) hc
  · apply Z.quot_le_upper_bound _ _ _ hc
    have h := Int.mul_le_mul_of_nonneg_right (show 1 <= c by omega) (show 0 <= s-1 by omega)
    simpa using h


theorem proof_of_max_fill_array2_safety_wit_7_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_safety_wit_7_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hcell := PreH12 i j (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_array2_safety_wit_7_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_safety_wit_7_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hcell := PreH12 i j (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_array2_safety_wit_10_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_safety_wit_10_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  have hi : i * grid_cols <= 100 * 100 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_array2_safety_wit_10_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_safety_wit_10_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  have hi : i * grid_cols <= 100 * 100 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_array2_safety_wit_11_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_safety_wit_11_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  have hi : i * grid_cols <= 100 * 100 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_array2_safety_wit_11_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_safety_wit_11_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  have hi : i * grid_cols <= 100 * 100 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_array2_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows i [] __default (by omega)]
  exact PreH11 i (by omega)

theorem proof_of_max_fill_array2_entail_wit_3_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_3_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hcell := PreH14 i j (by omega)
  entailer_with (omega)

theorem proof_of_max_fill_array2_entail_wit_3_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_3_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hcell := PreH14 i j (by omega)
  entailer_with (omega)

theorem proof_of_max_fill_array2_entail_wit_3_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_3_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_3_split_goal_spatial
  simp only [array_context_eq, array2_context_eq]
  pre_process
  rename_i hvalid
  have haddr : grid + (i * grid_cols + j) * sizeof(INT) =
      grid + i * grid_cols * sizeof(INT) + j * sizeof(INT) := by ring
  rw [haddr] at hvalid ⊢
  sep_apply (naive_C_Rules.IntArray.missing_i_merge_to_full
    (grid + i * grid_cols * sizeof(INT)) j grid_cols
    (Znth j (Znth i rows __default) 0) (Znth i rows __default) (by omega))
  rw [replace_Znth_Znth]
  change (naive_C_Rules.IntArray.full (naive_C_Rules.IntArray2.row_addr grid grid_cols i) grid_cols (Znth i rows __default) ** naive_C_Rules.IntArray2.missing_i grid i 0 grid_rows grid_cols rows) |-- _
  sep_apply (naive_C_Rules.IntArray2.missing_i_merge_to_full
    grid i grid_rows grid_cols rows (Znth i rows __default) (by omega))
  rw [replace_Znth_Znth]
  cancel
  all_goals exact hvalid

theorem proof_of_max_fill_array2_entail_wit_4_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_4_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  simp only [Int.add_mul, Int.one_mul]
  omega

theorem proof_of_max_fill_array2_entail_wit_4_1_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_4_1_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  omega

theorem proof_of_max_fill_array2_entail_wit_4_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_4_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  simp only [Int.add_mul, Int.one_mul]
  omega


theorem proof_of_max_fill_array2_safety_wit_7 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_safety_wit_7 := by
  right
  intro rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 state hs
  repeat' first
    | exact proof_of_max_fill_array2_safety_wit_7_split_goal_1 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 state hs
    | exact proof_of_max_fill_array2_safety_wit_7_split_goal_1 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
    | exact proof_of_max_fill_array2_safety_wit_7_split_goal_2 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 state hs
    | exact proof_of_max_fill_array2_safety_wit_7_split_goal_2 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_array2_safety_wit_10 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_safety_wit_10 := by
  right
  intro rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
  repeat' first
    | exact proof_of_max_fill_array2_safety_wit_10_split_goal_1 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
    | exact proof_of_max_fill_array2_safety_wit_10_split_goal_1 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
    | exact proof_of_max_fill_array2_safety_wit_10_split_goal_2 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
    | exact proof_of_max_fill_array2_safety_wit_10_split_goal_2 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_array2_safety_wit_11 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_safety_wit_11 := by
  right
  intro rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
  repeat' first
    | exact proof_of_max_fill_array2_safety_wit_11_split_goal_1 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
    | exact proof_of_max_fill_array2_safety_wit_11_split_goal_1 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
    | exact proof_of_max_fill_array2_safety_wit_11_split_goal_2 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
    | exact proof_of_max_fill_array2_safety_wit_11_split_goal_2 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_array2_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_2 := by
  right
  intro rows grid_rows grid_cols capacity i out __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs
  repeat' first
    | exact proof_of_max_fill_array2_entail_wit_2_split_goal_1 rows grid_rows grid_cols capacity i out __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs
    | exact proof_of_max_fill_array2_entail_wit_2_split_goal_1 rows grid_rows grid_cols capacity i out __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_array2_entail_wit_3 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_3 := by
  right
  intro rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
  repeat' first
    | exact proof_of_max_fill_array2_entail_wit_3_split_goal_1 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
    | exact proof_of_max_fill_array2_entail_wit_3_split_goal_1 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
    | exact proof_of_max_fill_array2_entail_wit_3_split_goal_2 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
    | exact proof_of_max_fill_array2_entail_wit_3_split_goal_2 rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
    | exact proof_of_max_fill_array2_entail_wit_3_split_goal_spatial rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
    | exact proof_of_max_fill_array2_entail_wit_3_split_goal_spatial rows grid grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_array2_entail_wit_4_1 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_4_1 := by
  right
  intro rows grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
  repeat' first
    | exact proof_of_max_fill_array2_entail_wit_4_1_split_goal_1 rows grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
    | exact proof_of_max_fill_array2_entail_wit_4_1_split_goal_1 rows grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
    | exact proof_of_max_fill_array2_entail_wit_4_1_split_goal_2 rows grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
    | exact proof_of_max_fill_array2_entail_wit_4_1_split_goal_2 rows grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_array2_entail_wit_4_2 : SimpleC.EE.QCP_demos_LLM.IntArray2D_goal.max_fill_array2_entail_wit_4_2 := by
  right
  intro rows grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
  repeat' first
    | exact proof_of_max_fill_array2_entail_wit_4_2_split_goal_1 rows grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 state hs
    | exact proof_of_max_fill_array2_entail_wit_4_2_split_goal_1 rows grid_rows grid_cols capacity i out j sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20
    | exact hs.2
    | exact hs
    | constructor

end SimpleC.EE.QCP_demos_LLM.IntArray2D_proof_manual
