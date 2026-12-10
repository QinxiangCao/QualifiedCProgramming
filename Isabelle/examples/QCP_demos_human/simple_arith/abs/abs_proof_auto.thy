theory abs_proof_auto
  imports abs_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: abs_goal.abs_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_abs_safety_wit_1 [abs_goal_vc_proofs]: "vc.abs_safety_wit_1"
  sorry

lemma proof_of_abs_safety_wit_2 [abs_goal_vc_proofs]: "vc.abs_safety_wit_2"
  sorry

end

end
