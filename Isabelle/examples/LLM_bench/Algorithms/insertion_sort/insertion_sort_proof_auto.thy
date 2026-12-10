theory insertion_sort_proof_auto
  imports insertion_sort_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: insertion_sort_goal.insertion_sort_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_sortArray_safety_wit_1 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_1"
  sorry

lemma proof_of_sortArray_safety_wit_2 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_2"
  sorry

lemma proof_of_sortArray_safety_wit_3 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_3"
  sorry

lemma proof_of_sortArray_safety_wit_4 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_4"
  sorry

lemma proof_of_sortArray_safety_wit_5 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_5"
  sorry

lemma proof_of_sortArray_safety_wit_6 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_6"
  sorry

lemma proof_of_sortArray_safety_wit_7 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_7"
  sorry

lemma proof_of_sortArray_safety_wit_8 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_8"
  sorry

lemma proof_of_sortArray_safety_wit_9 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_9"
  sorry

lemma proof_of_sortArray_safety_wit_10 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_10"
  sorry

lemma proof_of_sortArray_safety_wit_11 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_11"
  sorry

lemma proof_of_sortArray_safety_wit_12 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_12"
  sorry

lemma proof_of_sortArray_safety_wit_13 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_13"
  sorry

lemma proof_of_sortArray_safety_wit_14 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_14"
  sorry

lemma proof_of_sortArray_safety_wit_15 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_15"
  sorry

lemma proof_of_sortArray_safety_wit_16 [insertion_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_16"
  sorry

lemma proof_of_sortArray_partial_solve_wit_1 [insertion_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_1"
  sorry

lemma proof_of_sortArray_partial_solve_wit_2 [insertion_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_2"
  sorry

lemma proof_of_sortArray_partial_solve_wit_3 [insertion_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_3"
  sorry

lemma proof_of_sortArray_partial_solve_wit_4 [insertion_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_4"
  sorry

lemma proof_of_sortArray_partial_solve_wit_5 [insertion_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_5"
  sorry

lemma proof_of_sortArray_partial_solve_wit_6 [insertion_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_6"
  sorry

end

end
