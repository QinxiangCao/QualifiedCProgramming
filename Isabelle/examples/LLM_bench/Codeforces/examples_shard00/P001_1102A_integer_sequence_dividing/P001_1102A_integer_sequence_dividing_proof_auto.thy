theory P001_1102A_integer_sequence_dividing_proof_auto
  imports P001_1102A_integer_sequence_dividing_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P001_1102A_integer_sequence_dividing_goal.P001_1102A_integer_sequence_dividing_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_1 [P001_1102A_integer_sequence_dividing_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P001_1102A_integer_sequence_dividing_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P001_1102A_integer_sequence_dividing_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P001_1102A_integer_sequence_dividing_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P001_1102A_integer_sequence_dividing_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_safety_wit_6 [P001_1102A_integer_sequence_dividing_goal_vc_proofs]: "vc.solver_safety_wit_6"
  sorry

end

end
