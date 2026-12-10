theory pos_int_pair_proof_auto
  imports pos_int_pair_goal "Strategy_pos_int_pair.pos_int_pair_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: pos_int_pair_goal.pos_int_pair_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_diffx1_safety_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.diffx1_safety_wit_1"
  sorry

lemma proof_of_diffx1_entail_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.diffx1_entail_wit_1"
  sorry

lemma proof_of_diffx1_return_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.diffx1_return_wit_1"
  sorry

lemma proof_of_diffx1_partial_solve_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.diffx1_partial_solve_wit_1"
  sorry

lemma proof_of_diffx1_partial_solve_wit_2 [pos_int_pair_goal_vc_proofs]: "vc.diffx1_partial_solve_wit_2"
  sorry

lemma proof_of_diffx2_safety_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.diffx2_safety_wit_1"
  sorry

lemma proof_of_diffx2_entail_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.diffx2_entail_wit_1"
  sorry

lemma proof_of_diffx2_return_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.diffx2_return_wit_1"
  sorry

lemma proof_of_diffx2_partial_solve_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.diffx2_partial_solve_wit_1"
  sorry

lemma proof_of_diffx2_partial_solve_wit_2 [pos_int_pair_goal_vc_proofs]: "vc.diffx2_partial_solve_wit_2"
  sorry

lemma proof_of_getx_return_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.getx_return_wit_1"
  sorry

lemma proof_of_getx_partial_solve_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.getx_partial_solve_wit_1"
  sorry

lemma proof_of_slow_sub_safety_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_safety_wit_1"
  sorry

lemma proof_of_slow_sub_safety_wit_3 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_safety_wit_3"
  sorry

lemma proof_of_slow_sub_safety_wit_5 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_safety_wit_5"
  sorry

lemma proof_of_slow_sub_entail_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_entail_wit_1"
  sorry

lemma proof_of_slow_sub_entail_wit_2 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_entail_wit_2"
  sorry

lemma proof_of_slow_sub_partial_solve_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_partial_solve_wit_1"
  sorry

lemma proof_of_slow_sub_partial_solve_wit_2 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_partial_solve_wit_2"
  sorry

lemma proof_of_slow_sub_partial_solve_wit_3 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_partial_solve_wit_3"
  sorry

lemma proof_of_slow_sub_partial_solve_wit_4 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_partial_solve_wit_4"
  sorry

lemma proof_of_slow_sub_partial_solve_wit_5 [pos_int_pair_goal_vc_proofs]: "vc.slow_sub_partial_solve_wit_5"
  sorry

lemma proof_of_swap_entail_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.swap_entail_wit_1"
  sorry

lemma proof_of_swap_entail_wit_2 [pos_int_pair_goal_vc_proofs]: "vc.swap_entail_wit_2"
  sorry

lemma proof_of_swap_return_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.swap_return_wit_1"
  sorry

lemma proof_of_swap2_entail_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.swap2_entail_wit_1"
  sorry

lemma proof_of_swap2_return_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.swap2_return_wit_1"
  sorry

lemma proof_of_swap2_partial_solve_wit_1 [pos_int_pair_goal_vc_proofs]: "vc.swap2_partial_solve_wit_1"
  sorry

lemma proof_of_swap2_partial_solve_wit_2 [pos_int_pair_goal_vc_proofs]: "vc.swap2_partial_solve_wit_2"
  sorry

lemma proof_of_swap2_partial_solve_wit_3 [pos_int_pair_goal_vc_proofs]: "vc.swap2_partial_solve_wit_3"
  sorry

lemma proof_of_swap2_partial_solve_wit_4 [pos_int_pair_goal_vc_proofs]: "vc.swap2_partial_solve_wit_4"
  sorry

end

end
