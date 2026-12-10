theory selection_sort_proof_auto
  imports selection_sort_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: selection_sort_goal.selection_sort_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_sortArray_safety_wit_1 [selection_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_1"
  sorry

lemma proof_of_sortArray_safety_wit_2 [selection_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_2"
  sorry

lemma proof_of_sortArray_safety_wit_3 [selection_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_3"
  sorry

lemma proof_of_sortArray_safety_wit_4 [selection_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_4"
  sorry

lemma proof_of_sortArray_safety_wit_5 [selection_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_5"
  sorry

lemma proof_of_sortArray_safety_wit_6 [selection_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_6"
  sorry

lemma proof_of_sortArray_safety_wit_7 [selection_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_7"
  sorry

lemma proof_of_sortArray_safety_wit_8 [selection_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_8"
  sorry

lemma proof_of_sortArray_safety_wit_9 [selection_sort_goal_vc_proofs]: "vc.sortArray_safety_wit_9"
  sorry

lemma proof_of_sortArray_partial_solve_wit_1 [selection_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_1"
  sorry

lemma proof_of_sortArray_partial_solve_wit_2 [selection_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_2"
  sorry

lemma proof_of_sortArray_partial_solve_wit_3 [selection_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_3"
  sorry

lemma proof_of_sortArray_partial_solve_wit_4 [selection_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_4"
  sorry

lemma proof_of_sortArray_partial_solve_wit_5 [selection_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_5"
  sorry

lemma proof_of_sortArray_partial_solve_wit_6 [selection_sort_goal_vc_proofs]: "vc.sortArray_partial_solve_wit_6"
  sorry

end

end
