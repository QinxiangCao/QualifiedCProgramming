import SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_proof_manual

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
private theorem ptr_context_eq : proofRules.IntPtrArray2 = naive_C_Rules.IntPtrArray2 := rfl

private theorem quot_bounds (s c : Int) (hs : 0 < s) (hc : 0 < c) :
    0 <= Z.quot (s-1) c ∧ Z.quot (s-1) c <= s-1 := by
  constructor
  · exact Z.quot_pos _ _ (by omega) hc
  · apply Z.quot_le_upper_bound _ _ _ hc
    have h := Int.mul_le_mul_of_nonneg_right (show 1 <= c by omega) (show 0 <= s-1 by omega)
    simpa using h



theorem proof_of_max_fill_safety_wit_7_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_safety_wit_7_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows i [] __default (by omega)]
  have hcell := PreH18 i j (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_safety_wit_7_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_safety_wit_7_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows i [] __default (by omega)]
  have hcell := PreH18 i j (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_safety_wit_9_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_safety_wit_9_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  have hi : i * grid_cols <= 100 * 100 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_safety_wit_9_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_safety_wit_9_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  have hi : i * grid_cols <= 100 * 100 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_safety_wit_10_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_safety_wit_10_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  have hi : i * grid_cols <= 100 * 100 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_safety_wit_10_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_safety_wit_10_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  have hi : i * grid_cols <= 100 * 100 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  entailer_with (int_auto)

theorem proof_of_max_fill_entail_wit_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows i [] __default (by omega)]
  have hlen := PreH11 i (by omega)
  entailer_with (omega)

theorem proof_of_max_fill_entail_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows i __default [] (by omega)]
  cancel

theorem proof_of_max_fill_entail_wit_4_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_4_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows i [] __default (by omega)]
  have hcell := PreH18 i j (by omega)
  omega

theorem proof_of_max_fill_entail_wit_4_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_4_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows i [] __default (by omega)]
  have hcell := PreH18 i j (by omega)
  omega

theorem proof_of_max_fill_entail_wit_4_split_goal_3 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_4_split_goal_3 := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows i [] __default (by omega)]
  have hcell := PreH18 i j (by omega)
  omega

theorem proof_of_max_fill_entail_wit_4_split_goal_4 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_4_split_goal_4 := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows i [] __default (by omega)]
  have hcell := PreH18 i j (by omega)
  omega

theorem proof_of_max_fill_entail_wit_5_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_5_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_5_split_goal_spatial
  simp only [array_context_eq, ptr_context_eq]
  pre_process
  have hmerge := naive_C_Rules.IntPtrArray2.missing_i_merge_to_full
    grid i grid_rows row_ptr rows (Znth i rows []) (by omega)
  change (((grid+i*sizeof(PTR)) # Ptr |-> row_ptr) **
    naive_C_Rules.IntArray.full row_ptr (Zlength (Znth i rows [])) (Znth i rows []) **
    naive_C_Rules.IntPtrArray2.missing_i grid grid_rows i row_ptr rows |--
    naive_C_Rules.IntPtrArray2.full grid grid_rows (replace_Znth i (Znth i rows []) rows)) at hmerge
  sep_apply hmerge
  rw [replace_Znth_Znth]
  cancel

theorem proof_of_max_fill_entail_wit_6_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_6_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  try simp only [Int.add_mul, Int.one_mul]
  omega

theorem proof_of_max_fill_entail_wit_6_1_split_goal_2 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_6_1_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)
  have hq := quot_bounds sum capacity (by omega) (by omega)
  try simp only [Int.add_mul, Int.one_mul]
  omega

theorem proof_of_max_fill_entail_wit_6_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_6_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  try simp only [Int.add_mul, Int.one_mul]
  omega


theorem proof_of_max_fill_safety_wit_7 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_safety_wit_7 := by
  right
  intro rows grid grid_rows grid_cols capacity i out sum j row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
  repeat' first
    | exact proof_of_max_fill_safety_wit_7_split_goal_1 rows grid grid_rows grid_cols capacity i out sum j row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
    | exact proof_of_max_fill_safety_wit_7_split_goal_1 rows grid grid_rows grid_cols capacity i out sum j row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
    | exact proof_of_max_fill_safety_wit_7_split_goal_2 rows grid grid_rows grid_cols capacity i out sum j row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
    | exact proof_of_max_fill_safety_wit_7_split_goal_2 rows grid grid_rows grid_cols capacity i out sum j row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_safety_wit_9 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_safety_wit_9 := by
  right
  intro rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
  repeat' first
    | exact proof_of_max_fill_safety_wit_9_split_goal_1 rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
    | exact proof_of_max_fill_safety_wit_9_split_goal_1 rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
    | exact proof_of_max_fill_safety_wit_9_split_goal_2 rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
    | exact proof_of_max_fill_safety_wit_9_split_goal_2 rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_safety_wit_10 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_safety_wit_10 := by
  right
  intro rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
  repeat' first
    | exact proof_of_max_fill_safety_wit_10_split_goal_1 rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
    | exact proof_of_max_fill_safety_wit_10_split_goal_1 rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
    | exact proof_of_max_fill_safety_wit_10_split_goal_2 rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
    | exact proof_of_max_fill_safety_wit_10_split_goal_2 rows grid grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_2 := by
  aggressive_pre_process
  all_goals first
    | Goal_apply proof_of_max_fill_entail_wit_2_split_goal_spatial
    | Goal_apply proof_of_max_fill_entail_wit_2_split_goal_1

theorem proof_of_max_fill_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_4 := by
  right
  intro rows grid_rows grid_cols capacity i out sum j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
  repeat' first
    | exact proof_of_max_fill_entail_wit_4_split_goal_1 rows grid_rows grid_cols capacity i out sum j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
    | exact proof_of_max_fill_entail_wit_4_split_goal_1 rows grid_rows grid_cols capacity i out sum j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
    | exact proof_of_max_fill_entail_wit_4_split_goal_2 rows grid_rows grid_cols capacity i out sum j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
    | exact proof_of_max_fill_entail_wit_4_split_goal_2 rows grid_rows grid_cols capacity i out sum j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
    | exact proof_of_max_fill_entail_wit_4_split_goal_3 rows grid_rows grid_cols capacity i out sum j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
    | exact proof_of_max_fill_entail_wit_4_split_goal_3 rows grid_rows grid_cols capacity i out sum j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
    | exact proof_of_max_fill_entail_wit_4_split_goal_4 rows grid_rows grid_cols capacity i out sum j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
    | exact proof_of_max_fill_entail_wit_4_split_goal_4 rows grid_rows grid_cols capacity i out sum j __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_entail_wit_5 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_5 := by
  right
  intro rows grid grid_rows grid_cols capacity i out sum j row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
  repeat' first
    | exact proof_of_max_fill_entail_wit_5_split_goal_spatial rows grid grid_rows grid_cols capacity i out sum j row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 state hs
    | exact proof_of_max_fill_entail_wit_5_split_goal_spatial rows grid grid_rows grid_cols capacity i out sum j row_ptr __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_entail_wit_6_1 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_6_1 := by
  right
  intro rows grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
  repeat' first
    | exact proof_of_max_fill_entail_wit_6_1_split_goal_1 rows grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
    | exact proof_of_max_fill_entail_wit_6_1_split_goal_1 rows grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
    | exact proof_of_max_fill_entail_wit_6_1_split_goal_2 rows grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
    | exact proof_of_max_fill_entail_wit_6_1_split_goal_2 rows grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_max_fill_entail_wit_6_2 : SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_goal.max_fill_entail_wit_6_2 := by
  right
  intro rows grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
  repeat' first
    | exact proof_of_max_fill_entail_wit_6_2_split_goal_1 rows grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 state hs
    | exact proof_of_max_fill_entail_wit_6_2_split_goal_1 rows grid_rows grid_cols capacity i out sum __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
    | exact hs.2
    | exact hs
    | constructor

end SimpleC.EE.QCP_demos_LLM.IntPtrArray2D_proof_manual
