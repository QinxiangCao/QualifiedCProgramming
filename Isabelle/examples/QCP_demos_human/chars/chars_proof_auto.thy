theory chars_proof_auto
  imports chars_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: chars_goal.chars_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_chars_initialize_safety_wit_1 [chars_goal_vc_proofs]: "vc.chars_initialize_safety_wit_1"
  sorry

lemma proof_of_chars_initialize_safety_wit_2 [chars_goal_vc_proofs]: "vc.chars_initialize_safety_wit_2"
  sorry

lemma proof_of_chars_initialize_safety_wit_3 [chars_goal_vc_proofs]: "vc.chars_initialize_safety_wit_3"
  sorry

lemma proof_of_chars_initialize_partial_solve_wit_1 [chars_goal_vc_proofs]: "vc.chars_initialize_partial_solve_wit_1"
  sorry

end

end
