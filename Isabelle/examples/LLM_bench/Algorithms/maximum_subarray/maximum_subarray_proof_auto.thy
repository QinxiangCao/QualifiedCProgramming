theory maximum_subarray_proof_auto
  imports maximum_subarray_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: maximum_subarray_goal.maximum_subarray_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_max_sub_array_safety_wit_1 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_safety_wit_1"
  sorry

lemma proof_of_max_sub_array_safety_wit_2 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_safety_wit_2"
  sorry

lemma proof_of_max_sub_array_safety_wit_3 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_safety_wit_3"
  sorry

lemma proof_of_max_sub_array_safety_wit_4 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_safety_wit_4"
  sorry

lemma proof_of_max_sub_array_safety_wit_5 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_safety_wit_5"
  sorry

lemma proof_of_max_sub_array_safety_wit_7 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_safety_wit_7"
  sorry

lemma proof_of_max_sub_array_safety_wit_8 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_safety_wit_8"
  sorry

lemma proof_of_max_sub_array_partial_solve_wit_1 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_partial_solve_wit_1"
  sorry

lemma proof_of_max_sub_array_partial_solve_wit_2 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_partial_solve_wit_2"
  sorry

lemma proof_of_max_sub_array_partial_solve_wit_3 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_partial_solve_wit_3"
  sorry

lemma proof_of_max_sub_array_partial_solve_wit_4 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_partial_solve_wit_4"
  sorry

lemma proof_of_max_sub_array_partial_solve_wit_5 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_partial_solve_wit_5"
  sorry

lemma proof_of_max_sub_array_partial_solve_wit_6 [maximum_subarray_goal_vc_proofs]: "vc.max_sub_array_partial_solve_wit_6"
  sorry

end

end
