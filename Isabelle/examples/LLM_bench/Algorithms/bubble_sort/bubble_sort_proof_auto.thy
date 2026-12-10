theory bubble_sort_proof_auto
  imports bubble_sort_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: bubble_sort_goal.bubble_sort_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_sortArray_safety_wit_1 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_1"
  sorry

lemma proof_of_sortArray_safety_wit_2 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_2"
  sorry

lemma proof_of_sortArray_safety_wit_3 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_3"
  sorry

lemma proof_of_sortArray_safety_wit_4 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_4"
  sorry

lemma proof_of_sortArray_safety_wit_5 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_5"
  sorry

lemma proof_of_sortArray_safety_wit_6 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_6"
  sorry

lemma proof_of_sortArray_safety_wit_7 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_7"
  sorry

lemma proof_of_sortArray_safety_wit_8 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_8"
  sorry

lemma proof_of_sortArray_safety_wit_9 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_9"
  sorry

lemma proof_of_sortArray_safety_wit_10 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_10"
  sorry

lemma proof_of_sortArray_safety_wit_11 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_11"
  sorry

lemma proof_of_sortArray_safety_wit_12 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_12"
  sorry

lemma proof_of_sortArray_safety_wit_13 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_13"
  sorry

lemma proof_of_sortArray_safety_wit_14 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_14"
  sorry

lemma proof_of_sortArray_safety_wit_15 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_15"
  sorry

lemma proof_of_sortArray_safety_wit_16 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_16"
  sorry

lemma proof_of_sortArray_safety_wit_17 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_17"
  sorry

lemma proof_of_sortArray_safety_wit_18 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_18"
  sorry

lemma proof_of_sortArray_safety_wit_19 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_19"
  sorry

lemma proof_of_sortArray_safety_wit_20 [bubble_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_20"
  sorry

lemma proof_of_sortArray_partial_solve_wit_1 [bubble_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_1"
  sorry

lemma proof_of_sortArray_partial_solve_wit_2 [bubble_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_2"
  sorry

lemma proof_of_sortArray_partial_solve_wit_3 [bubble_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_3"
  sorry

lemma proof_of_sortArray_partial_solve_wit_4 [bubble_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_4"
  sorry

lemma proof_of_sortArray_partial_solve_wit_5 [bubble_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_5"
  sorry

lemma proof_of_sortArray_partial_solve_wit_6 [bubble_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_6"
  sorry

end

end
