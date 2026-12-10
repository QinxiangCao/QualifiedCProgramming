theory gcd_proof_auto
  imports gcd_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: gcd_goal.gcd_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_gcd_safety_wit_1 [gcd_goal_vc_proofs]: "vc.gcd_safety_wit_1"
  sorry

lemma proof_of_gcd_safety_wit_2 [gcd_goal_vc_proofs]: "vc.gcd_safety_wit_2"
  sorry

lemma proof_of_gcd_entail_wit_1 [gcd_goal_vc_proofs]: "vc.gcd_entail_wit_1"
  sorry

lemma proof_of_gcd_partial_solve_wit_1 [gcd_goal_vc_proofs]: "vc.gcd_partial_solve_wit_1"
  sorry

lemma proof_of_gcd_partial_solve_wit_2 [gcd_goal_vc_proofs]: "vc.gcd_partial_solve_wit_2"
  sorry

end

end
