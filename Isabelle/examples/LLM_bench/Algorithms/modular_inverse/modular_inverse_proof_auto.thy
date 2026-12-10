theory modular_inverse_proof_auto
  imports modular_inverse_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: modular_inverse_goal.modular_inverse_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_modular_inverse_safety_wit_1 [modular_inverse_goal_vc_proofs]: "vc.modular_inverse_safety_wit_1"
  sorry

lemma proof_of_modular_inverse_safety_wit_2 [modular_inverse_goal_vc_proofs]: "vc.modular_inverse_safety_wit_2"
  sorry

lemma proof_of_modular_inverse_safety_wit_3 [modular_inverse_goal_vc_proofs]: "vc.modular_inverse_safety_wit_3"
  sorry

lemma proof_of_modular_inverse_partial_solve_wit_1_pure [modular_inverse_goal_vc_proofs]: "vc.modular_inverse_partial_solve_wit_1_pure"
  sorry

lemma proof_of_modular_inverse_partial_solve_wit_1 [modular_inverse_goal_vc_proofs]: "vc.modular_inverse_partial_solve_wit_1"
  sorry

end

end
