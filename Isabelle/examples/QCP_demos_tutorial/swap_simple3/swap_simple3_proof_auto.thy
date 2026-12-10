theory swap_simple3_proof_auto
  imports swap_simple3_goal "Strategy_swap_simple3.swap_simple3_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: swap_simple3_goal.swap_simple3_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_swap_int_pair_return_wit_1 [swap_simple3_goal_vc_proofs]: "vc.swap_int_pair_return_wit_1"
  sorry

lemma proof_of_swap_int_pair_partial_solve_wit_1 [swap_simple3_goal_vc_proofs]: "vc.swap_int_pair_partial_solve_wit_1"
  sorry

lemma proof_of_swap_int_pair_partial_solve_wit_2 [swap_simple3_goal_vc_proofs]: "vc.swap_int_pair_partial_solve_wit_2"
  sorry

lemma proof_of_swap_int_pair_partial_solve_wit_3 [swap_simple3_goal_vc_proofs]: "vc.swap_int_pair_partial_solve_wit_3"
  sorry

lemma proof_of_swap_int_pair_partial_solve_wit_4 [swap_simple3_goal_vc_proofs]: "vc.swap_int_pair_partial_solve_wit_4"
  sorry

end

end
