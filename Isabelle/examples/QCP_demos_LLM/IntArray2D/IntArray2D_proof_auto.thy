theory IntArray2D_proof_auto
  imports IntArray2D_goal "Strategy_array2.array2_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: IntArray2D_goal.IntArray2D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_max_fill_array2_safety_wit_1 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_1"
  sorry

lemma proof_of_max_fill_array2_safety_wit_2 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_2"
  sorry

lemma proof_of_max_fill_array2_safety_wit_3 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_3"
  sorry

lemma proof_of_max_fill_array2_safety_wit_4 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_4"
  sorry

lemma proof_of_max_fill_array2_safety_wit_5 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_5"
  sorry

lemma proof_of_max_fill_array2_safety_wit_6 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_6"
  sorry

lemma proof_of_max_fill_array2_safety_wit_8 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_8"
  sorry

lemma proof_of_max_fill_array2_safety_wit_9 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_9"
  sorry

lemma proof_of_max_fill_array2_safety_wit_12 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_12"
  sorry

lemma proof_of_max_fill_array2_safety_wit_13 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_13"
  sorry

lemma proof_of_max_fill_array2_safety_wit_14 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_14"
  sorry

lemma proof_of_max_fill_array2_safety_wit_15 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_15"
  sorry

lemma proof_of_max_fill_array2_safety_wit_16 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_16"
  sorry

lemma proof_of_max_fill_array2_safety_wit_17 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_17"
  sorry

lemma proof_of_max_fill_array2_safety_wit_18 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_18"
  sorry

lemma proof_of_max_fill_array2_safety_wit_19 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_19"
  sorry

lemma proof_of_max_fill_array2_entail_wit_1 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_entail_wit_1"
  sorry

lemma proof_of_max_fill_array2_return_wit_1 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_return_wit_1"
  sorry

lemma proof_of_max_fill_array2_partial_solve_wit_1 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_partial_solve_wit_1"
  sorry

end

end
