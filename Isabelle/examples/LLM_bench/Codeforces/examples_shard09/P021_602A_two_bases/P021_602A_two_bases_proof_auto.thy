theory P021_602A_two_bases_proof_auto
  imports P021_602A_two_bases_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P021_602A_two_bases_goal.P021_602A_two_bases_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_numeral_value_safety_wit_1 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_safety_wit_1"
  sorry

lemma proof_of_numeral_value_safety_wit_2 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_safety_wit_2"
  sorry

lemma proof_of_numeral_value_safety_wit_3 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_safety_wit_3"
  sorry

lemma proof_of_numeral_value_safety_wit_4 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_safety_wit_4"
  sorry

lemma proof_of_numeral_value_partial_solve_wit_1 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_partial_solve_wit_1"
  sorry

lemma proof_of_solver_safety_wit_1 [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

lemma proof_of_solver_partial_solve_wit_2 [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_partial_solve_wit_2"
  sorry

end

end
