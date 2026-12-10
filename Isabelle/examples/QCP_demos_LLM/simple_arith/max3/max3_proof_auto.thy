theory max3_proof_auto
  imports max3_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: max3_goal.max3_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_max3_return_wit_1 [max3_goal_vc_proofs]: "vc.max3_return_wit_1"
  sorry

lemma proof_of_max3_return_wit_2 [max3_goal_vc_proofs]: "vc.max3_return_wit_2"
  sorry

lemma proof_of_max3_return_wit_3 [max3_goal_vc_proofs]: "vc.max3_return_wit_3"
  sorry

lemma proof_of_max3_return_wit_4 [max3_goal_vc_proofs]: "vc.max3_return_wit_4"
  sorry

end

end
