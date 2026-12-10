theory IntPtrArray2D_proof_auto
  imports IntPtrArray2D_goal "Strategy_int_ptr_array2.int_ptr_array2_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: IntPtrArray2D_goal.IntPtrArray2D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_max_fill_safety_wit_1 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_1"
  sorry

lemma proof_of_max_fill_safety_wit_2 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_2"
  sorry

lemma proof_of_max_fill_safety_wit_3 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_3"
  sorry

lemma proof_of_max_fill_safety_wit_4 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_4"
  sorry

lemma proof_of_max_fill_safety_wit_5 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_5"
  sorry

lemma proof_of_max_fill_safety_wit_6 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_6"
  sorry

lemma proof_of_max_fill_safety_wit_8 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_8"
  sorry

lemma proof_of_max_fill_safety_wit_11 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_11"
  sorry

lemma proof_of_max_fill_safety_wit_12 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_12"
  sorry

lemma proof_of_max_fill_safety_wit_13 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_13"
  sorry

lemma proof_of_max_fill_safety_wit_14 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_14"
  sorry

lemma proof_of_max_fill_safety_wit_15 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_15"
  sorry

lemma proof_of_max_fill_safety_wit_16 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_16"
  sorry

lemma proof_of_max_fill_safety_wit_17 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_17"
  sorry

lemma proof_of_max_fill_safety_wit_18 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_18"
  sorry

lemma proof_of_max_fill_entail_wit_1 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_1"
  sorry

lemma proof_of_max_fill_entail_wit_3 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_3"
  sorry

lemma proof_of_max_fill_return_wit_1 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_return_wit_1"
  sorry

lemma proof_of_max_fill_partial_solve_wit_1 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_partial_solve_wit_1"
  sorry

end

end
