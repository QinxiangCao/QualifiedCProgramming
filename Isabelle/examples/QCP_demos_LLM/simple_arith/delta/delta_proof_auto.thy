theory delta_proof_auto
  imports delta_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: delta_goal.delta_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_delta_safety_wit_1 [delta_goal_vc_proofs]: "vc.delta_safety_wit_1"
  sorry

lemma proof_of_delta_safety_wit_2 [delta_goal_vc_proofs]: "vc.delta_safety_wit_2"
  sorry

end

end
