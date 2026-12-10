theory modular_power_proof_auto
  imports modular_power_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: modular_power_goal.modular_power_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_modular_power_safety_wit_1 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_1"
  sorry

lemma proof_of_modular_power_safety_wit_2 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_2"
  sorry

lemma proof_of_modular_power_safety_wit_3 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_3"
  sorry

lemma proof_of_modular_power_safety_wit_4 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_4"
  sorry

lemma proof_of_modular_power_safety_wit_5 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_5"
  sorry

lemma proof_of_modular_power_safety_wit_6 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_6"
  sorry

lemma proof_of_modular_power_safety_wit_7 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_7"
  sorry

lemma proof_of_modular_power_safety_wit_8 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_8"
  sorry

lemma proof_of_modular_power_safety_wit_9 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_9"
  sorry

lemma proof_of_modular_power_safety_wit_10 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_10"
  sorry

lemma proof_of_modular_power_safety_wit_11 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_11"
  sorry

lemma proof_of_modular_power_safety_wit_12 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_12"
  sorry

lemma proof_of_modular_power_safety_wit_13 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_13"
  sorry

lemma proof_of_modular_power_safety_wit_14 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_14"
  sorry

lemma proof_of_modular_power_safety_wit_15 [modular_power_goal_vc_proofs]: "vc.modular_power_safety_wit_15"
  sorry

end

end
