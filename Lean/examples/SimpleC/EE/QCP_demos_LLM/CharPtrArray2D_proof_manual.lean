import SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal

set_option linter.unusedVariables false

namespace SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_proof_manual

open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
private noncomputable abbrev proofRules : AggregateRules :=
  { naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian }
private theorem array_context_eq : proofRules.CharArray = naive_C_Rules.CharArray := rfl
private theorem ptr_context_eq : proofRules.CharPtrArray2 = naive_C_Rules.CharPtrArray2 := rfl


theorem proof_of_check_dict_case_safety_wit_39_split_goal_1 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_safety_wit_39_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hrow := PreH18 k ⟨PreH13, PreH14⟩
  entailer_with (int_auto)

theorem proof_of_check_dict_case_safety_wit_39_split_goal_2 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_safety_wit_39_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)

theorem proof_of_check_dict_case_safety_wit_41_split_goal_1 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_safety_wit_41_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hrow := PreH16 k ⟨PreH11, PreH12⟩
  entailer_with (int_auto)

theorem proof_of_check_dict_case_safety_wit_41_split_goal_2 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_safety_wit_41_split_goal_2 := by
  LLM_pre_process (first | omega | int_auto)

theorem proof_of_check_dict_case_entail_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_2_split_goal_spatial := by
  LLM_pre_process (first | omega | int_auto)
  rw [Znth_indep rows k __default [] (by omega)]
  cancel

theorem proof_of_check_dict_case_entail_wit_4_split_goal_1 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_4_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  exact (PreH6 k ⟨PreH1, PreH2⟩).1.1

theorem proof_of_check_dict_case_entail_wit_5_1_split_goal_1 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_5_1_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hrow := PreH18 k (by omega)
  have hne : i ≠ Zlength (Znth k rows []) - 1 := by
    intro heq
    rw [heq] at PreH10
    exact PreH10 hrow.2
  omega

theorem proof_of_check_dict_case_entail_wit_5_2_split_goal_1 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_5_2_split_goal_1 := by
  LLM_pre_process (first | omega | int_auto)
  have hrow := PreH16 k (by omega)
  have hne : i ≠ Zlength (Znth k rows []) - 1 := by
    intro heq
    rw [heq] at PreH8
    exact PreH8 hrow.2
  omega

theorem proof_of_check_dict_case_entail_wit_6_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_6_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_6_split_goal_spatial
  simp only [array_context_eq, ptr_context_eq]
  pre_process
  have hmerge := naive_C_Rules.CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows []) (by omega)
  change (((keys+k*sizeof(PTR)) # Ptr |-> row_ptr) **
    naive_C_Rules.CharArray.full row_ptr (Zlength (Znth k rows [])) (Znth k rows []) **
    naive_C_Rules.CharPtrArray2.missing_i keys dict_size k row_ptr rows |--
    naive_C_Rules.CharPtrArray2.full keys dict_size (replace_Znth k (Znth k rows []) rows)) at hmerge
  sep_apply hmerge
  rw [replace_Znth_Znth]
  cancel

theorem proof_of_check_dict_case_return_wit_2_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_2_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_2_split_goal_spatial
  simp only [array_context_eq, ptr_context_eq]
  pre_process
  have hmerge := naive_C_Rules.CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows []) (by omega)
  change (((keys+k*sizeof(PTR)) # Ptr |-> row_ptr) **
    naive_C_Rules.CharArray.full row_ptr (Zlength (Znth k rows [])) (Znth k rows []) **
    naive_C_Rules.CharPtrArray2.missing_i keys dict_size k row_ptr rows |--
    naive_C_Rules.CharPtrArray2.full keys dict_size (replace_Znth k (Znth k rows []) rows)) at hmerge
  sep_apply hmerge
  rw [replace_Znth_Znth]
  cancel

theorem proof_of_check_dict_case_return_wit_3_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_3_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_3_split_goal_spatial
  simp only [array_context_eq, ptr_context_eq]
  pre_process
  have hmerge := naive_C_Rules.CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows []) (by omega)
  change (((keys+k*sizeof(PTR)) # Ptr |-> row_ptr) **
    naive_C_Rules.CharArray.full row_ptr (Zlength (Znth k rows [])) (Znth k rows []) **
    naive_C_Rules.CharPtrArray2.missing_i keys dict_size k row_ptr rows |--
    naive_C_Rules.CharPtrArray2.full keys dict_size (replace_Znth k (Znth k rows []) rows)) at hmerge
  sep_apply hmerge
  rw [replace_Znth_Znth]
  cancel

theorem proof_of_check_dict_case_return_wit_4_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_4_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_4_split_goal_spatial
  simp only [array_context_eq, ptr_context_eq]
  pre_process
  have hmerge := naive_C_Rules.CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows []) (by omega)
  change (((keys+k*sizeof(PTR)) # Ptr |-> row_ptr) **
    naive_C_Rules.CharArray.full row_ptr (Zlength (Znth k rows [])) (Znth k rows []) **
    naive_C_Rules.CharPtrArray2.missing_i keys dict_size k row_ptr rows |--
    naive_C_Rules.CharPtrArray2.full keys dict_size (replace_Znth k (Znth k rows []) rows)) at hmerge
  sep_apply hmerge
  rw [replace_Znth_Znth]
  cancel

theorem proof_of_check_dict_case_return_wit_5_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_5_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_5_split_goal_spatial
  simp only [array_context_eq, ptr_context_eq]
  pre_process
  have hmerge := naive_C_Rules.CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows []) (by omega)
  change (((keys+k*sizeof(PTR)) # Ptr |-> row_ptr) **
    naive_C_Rules.CharArray.full row_ptr (Zlength (Znth k rows [])) (Znth k rows []) **
    naive_C_Rules.CharPtrArray2.missing_i keys dict_size k row_ptr rows |--
    naive_C_Rules.CharPtrArray2.full keys dict_size (replace_Znth k (Znth k rows []) rows)) at hmerge
  sep_apply hmerge
  rw [replace_Znth_Znth]
  cancel

theorem proof_of_check_dict_case_return_wit_6_split_goal_spatial : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_6_split_goal_spatial := by
  unfold SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_6_split_goal_spatial
  simp only [array_context_eq, ptr_context_eq]
  pre_process
  have hmerge := naive_C_Rules.CharPtrArray2.missing_i_merge_to_full
    keys k dict_size row_ptr rows (Znth k rows []) (by omega)
  change (((keys+k*sizeof(PTR)) # Ptr |-> row_ptr) **
    naive_C_Rules.CharArray.full row_ptr (Zlength (Znth k rows [])) (Znth k rows []) **
    naive_C_Rules.CharPtrArray2.missing_i keys dict_size k row_ptr rows |--
    naive_C_Rules.CharPtrArray2.full keys dict_size (replace_Znth k (Znth k rows []) rows)) at hmerge
  sep_apply hmerge
  rw [replace_Znth_Znth]
  cancel


theorem proof_of_check_dict_case_safety_wit_39 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_safety_wit_39 := by
  right
  intro rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 state hs
  repeat' first
    | exact proof_of_check_dict_case_safety_wit_39_split_goal_1 rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 state hs
    | exact proof_of_check_dict_case_safety_wit_39_split_goal_1 rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
    | exact proof_of_check_dict_case_safety_wit_39_split_goal_2 rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 state hs
    | exact proof_of_check_dict_case_safety_wit_39_split_goal_2 rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_safety_wit_41 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_safety_wit_41 := by
  right
  intro rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
  repeat' first
    | exact proof_of_check_dict_case_safety_wit_41_split_goal_1 rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
    | exact proof_of_check_dict_case_safety_wit_41_split_goal_1 rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
    | exact proof_of_check_dict_case_safety_wit_41_split_goal_2 rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
    | exact proof_of_check_dict_case_safety_wit_41_split_goal_2 rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_entail_wit_2 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_2 := by
  right
  intro rows dict_size k isupper islower row_ptr_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 state hs
  repeat' first
    | exact proof_of_check_dict_case_entail_wit_2_split_goal_spatial rows dict_size k isupper islower row_ptr_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 state hs
    | exact proof_of_check_dict_case_entail_wit_2_split_goal_spatial rows dict_size k isupper islower row_ptr_2 __default PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_entail_wit_4 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_4 := by
  right
  intro rows dict_size k isupper islower PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs
  repeat' first
    | exact proof_of_check_dict_case_entail_wit_4_split_goal_1 rows dict_size k isupper islower PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 state hs
    | exact proof_of_check_dict_case_entail_wit_4_split_goal_1 rows dict_size k isupper islower PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_entail_wit_5_1 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_5_1 := by
  right
  intro rows dict_size k isupper islower i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 state hs
  repeat' first
    | exact proof_of_check_dict_case_entail_wit_5_1_split_goal_1 rows dict_size k isupper islower i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 state hs
    | exact proof_of_check_dict_case_entail_wit_5_1_split_goal_1 rows dict_size k isupper islower i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_entail_wit_5_2 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_5_2 := by
  right
  intro rows dict_size k isupper islower i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
  repeat' first
    | exact proof_of_check_dict_case_entail_wit_5_2_split_goal_1 rows dict_size k isupper islower i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
    | exact proof_of_check_dict_case_entail_wit_5_2_split_goal_1 rows dict_size k isupper islower i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_entail_wit_6 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_entail_wit_6 := by
  right
  intro rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs
  repeat' first
    | exact proof_of_check_dict_case_entail_wit_6_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 state hs
    | exact proof_of_check_dict_case_entail_wit_6_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_return_wit_2 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_2 := by
  right
  intro rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 state hs
  repeat' first
    | exact proof_of_check_dict_case_return_wit_2_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 state hs
    | exact proof_of_check_dict_case_return_wit_2_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_return_wit_3 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_3 := by
  right
  intro rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
  repeat' first
    | exact proof_of_check_dict_case_return_wit_3_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 state hs
    | exact proof_of_check_dict_case_return_wit_3_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_return_wit_4 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_4 := by
  right
  intro rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 state hs
  repeat' first
    | exact proof_of_check_dict_case_return_wit_4_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 state hs
    | exact proof_of_check_dict_case_return_wit_4_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_return_wit_5 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_5 := by
  right
  intro rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 state hs
  repeat' first
    | exact proof_of_check_dict_case_return_wit_5_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 state hs
    | exact proof_of_check_dict_case_return_wit_5_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
    | exact hs.2
    | exact hs
    | constructor

theorem proof_of_check_dict_case_return_wit_6 : SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_goal.check_dict_case_return_wit_6 := by
  right
  intro rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 state hs
  repeat' first
    | exact proof_of_check_dict_case_return_wit_6_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 state hs
    | exact proof_of_check_dict_case_return_wit_6_split_goal_spatial rows keys dict_size k isupper islower i row_ptr PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18
    | exact hs.2
    | exact hs
    | constructor


end SimpleC.EE.QCP_demos_LLM.CharPtrArray2D_proof_manual
