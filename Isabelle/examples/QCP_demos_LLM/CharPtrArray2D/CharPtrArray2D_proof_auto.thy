theory CharPtrArray2D_proof_auto
  imports CharPtrArray2D_goal "Strategy_ptr_array2.ptr_array2_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: CharPtrArray2D_goal.CharPtrArray2D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_check_dict_case_safety_wit_1 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_1"
  sorry

lemma proof_of_check_dict_case_safety_wit_2 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_2"
  sorry

lemma proof_of_check_dict_case_safety_wit_3 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_3"
  sorry

lemma proof_of_check_dict_case_safety_wit_4 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_4"
  sorry

lemma proof_of_check_dict_case_safety_wit_5 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_5"
  sorry

lemma proof_of_check_dict_case_safety_wit_6 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_6"
  sorry

lemma proof_of_check_dict_case_safety_wit_7 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_7"
  sorry

lemma proof_of_check_dict_case_safety_wit_8 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_8"
  sorry

lemma proof_of_check_dict_case_safety_wit_9 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_9"
  sorry

lemma proof_of_check_dict_case_safety_wit_10 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_10"
  sorry

lemma proof_of_check_dict_case_safety_wit_11 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_11"
  sorry

lemma proof_of_check_dict_case_safety_wit_12 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_12"
  sorry

lemma proof_of_check_dict_case_safety_wit_13 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_13"
  sorry

lemma proof_of_check_dict_case_safety_wit_14 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_14"
  sorry

lemma proof_of_check_dict_case_safety_wit_15 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_15"
  sorry

lemma proof_of_check_dict_case_safety_wit_16 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_16"
  sorry

lemma proof_of_check_dict_case_safety_wit_17 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_17"
  sorry

lemma proof_of_check_dict_case_safety_wit_18 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_18"
  sorry

lemma proof_of_check_dict_case_safety_wit_19 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_19"
  sorry

lemma proof_of_check_dict_case_safety_wit_20 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_20"
  sorry

lemma proof_of_check_dict_case_safety_wit_21 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_21"
  sorry

lemma proof_of_check_dict_case_safety_wit_22 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_22"
  sorry

lemma proof_of_check_dict_case_safety_wit_23 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_23"
  sorry

lemma proof_of_check_dict_case_safety_wit_24 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_24"
  sorry

lemma proof_of_check_dict_case_safety_wit_25 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_25"
  sorry

lemma proof_of_check_dict_case_safety_wit_26 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_26"
  sorry

lemma proof_of_check_dict_case_safety_wit_27 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_27"
  sorry

lemma proof_of_check_dict_case_safety_wit_28 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_28"
  sorry

lemma proof_of_check_dict_case_safety_wit_29 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_29"
  sorry

lemma proof_of_check_dict_case_safety_wit_30 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_30"
  sorry

lemma proof_of_check_dict_case_safety_wit_31 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_31"
  sorry

lemma proof_of_check_dict_case_safety_wit_32 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_32"
  sorry

lemma proof_of_check_dict_case_safety_wit_33 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_33"
  sorry

lemma proof_of_check_dict_case_safety_wit_34 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_34"
  sorry

lemma proof_of_check_dict_case_safety_wit_35 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_35"
  sorry

lemma proof_of_check_dict_case_safety_wit_36 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_36"
  sorry

lemma proof_of_check_dict_case_safety_wit_37 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_37"
  sorry

lemma proof_of_check_dict_case_safety_wit_38 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_38"
  sorry

lemma proof_of_check_dict_case_safety_wit_40 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_40"
  sorry

lemma proof_of_check_dict_case_safety_wit_42 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_42"
  sorry

lemma proof_of_check_dict_case_safety_wit_43 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_43"
  sorry

lemma proof_of_check_dict_case_safety_wit_44 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_44"
  sorry

lemma proof_of_check_dict_case_safety_wit_45 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_safety_wit_45"
  sorry

lemma proof_of_check_dict_case_entail_wit_1 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_1"
  sorry

lemma proof_of_check_dict_case_entail_wit_3 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_3"
  sorry

lemma proof_of_check_dict_case_entail_wit_7 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_entail_wit_7"
  sorry

lemma proof_of_check_dict_case_return_wit_1 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_1"
  sorry

lemma proof_of_check_dict_case_return_wit_7 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_return_wit_7"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_1 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_1"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_2 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_2"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_3 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_3"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_4 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_4"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_5 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_5"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_6 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_6"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_7 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_7"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_8 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_8"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_9 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_9"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_10 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_10"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_11 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_11"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_12 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_12"
  sorry

lemma proof_of_check_dict_case_partial_solve_wit_13 [CharPtrArray2D_goal_vc_proofs]: "vc.check_dict_case_partial_solve_wit_13"
  sorry

end

end
