theory swap_proof_auto
  imports swap_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: swap_goal.swap_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_swap_return_wit_1_eq [swap_goal_vc_proofs]: "vc.swap_return_wit_1_eq"
  sorry

lemma proof_of_swap_return_wit_2_neq [swap_goal_vc_proofs]: "vc.swap_return_wit_2_neq"
  sorry

lemma proof_of_swap_partial_solve_wit_1_eq [swap_goal_vc_proofs]: "vc.swap_partial_solve_wit_1_eq"
  sorry

lemma proof_of_swap_partial_solve_wit_2_eq [swap_goal_vc_proofs]: "vc.swap_partial_solve_wit_2_eq"
  sorry

lemma proof_of_swap_partial_solve_wit_3_eq [swap_goal_vc_proofs]: "vc.swap_partial_solve_wit_3_eq"
  sorry

lemma proof_of_swap_test1_return_wit_1 [swap_goal_vc_proofs]: "vc.swap_test1_return_wit_1"
  sorry

lemma proof_of_swap_test1_partial_solve_wit_1 [swap_goal_vc_proofs]: "vc.swap_test1_partial_solve_wit_1"
  sorry

lemma proof_of_swap_test2_return_wit_1 [swap_goal_vc_proofs]: "vc.swap_test2_return_wit_1"
  sorry

lemma proof_of_swap_test2_partial_solve_wit_1 [swap_goal_vc_proofs]: "vc.swap_test2_partial_solve_wit_1"
  sorry

end

end
