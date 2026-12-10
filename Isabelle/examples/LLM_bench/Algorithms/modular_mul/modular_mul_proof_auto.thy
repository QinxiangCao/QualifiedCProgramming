theory modular_mul_proof_auto
  imports modular_mul_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: modular_mul_goal.modular_mul_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_modular_mul_safety_wit_1 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_1"
  sorry

lemma proof_of_modular_mul_safety_wit_2 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_2"
  sorry

lemma proof_of_modular_mul_safety_wit_3 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_3"
  sorry

lemma proof_of_modular_mul_safety_wit_4 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_4"
  sorry

lemma proof_of_modular_mul_safety_wit_5 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_5"
  sorry

lemma proof_of_modular_mul_safety_wit_6 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_6"
  sorry

lemma proof_of_modular_mul_safety_wit_7 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_7"
  sorry

lemma proof_of_modular_mul_safety_wit_8 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_8"
  sorry

lemma proof_of_modular_mul_safety_wit_9 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_9"
  sorry

lemma proof_of_modular_mul_safety_wit_10 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_10"
  sorry

lemma proof_of_modular_mul_safety_wit_11 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_11"
  sorry

lemma proof_of_modular_mul_safety_wit_12 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_12"
  sorry

lemma proof_of_modular_mul_safety_wit_13 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_13"
  sorry

lemma proof_of_modular_mul_safety_wit_14 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_14"
  sorry

lemma proof_of_modular_mul_safety_wit_15 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_15"
  sorry

lemma proof_of_modular_mul_safety_wit_16 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_16"
  sorry

lemma proof_of_modular_mul_safety_wit_17 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_17"
  sorry

lemma proof_of_modular_mul_safety_wit_18 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_18"
  sorry

lemma proof_of_modular_mul_safety_wit_19 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_19"
  sorry

lemma proof_of_modular_mul_safety_wit_20 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_20"
  sorry

lemma proof_of_modular_mul_safety_wit_21 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_21"
  sorry

lemma proof_of_modular_mul_safety_wit_22 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_22"
  sorry

lemma proof_of_modular_mul_safety_wit_23 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_23"
  sorry

lemma proof_of_modular_mul_safety_wit_24 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_24"
  sorry

lemma proof_of_modular_mul_safety_wit_25 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_25"
  sorry

lemma proof_of_modular_mul_safety_wit_26 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_26"
  sorry

lemma proof_of_modular_mul_safety_wit_27 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_27"
  sorry

lemma proof_of_modular_mul_safety_wit_28 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_28"
  sorry

lemma proof_of_modular_mul_safety_wit_29 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_29"
  sorry

lemma proof_of_modular_mul_safety_wit_30 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_30"
  sorry

lemma proof_of_modular_mul_safety_wit_31 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_31"
  sorry

lemma proof_of_modular_mul_safety_wit_32 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_32"
  sorry

lemma proof_of_modular_mul_safety_wit_33 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_33"
  sorry

lemma proof_of_modular_mul_safety_wit_34 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_34"
  sorry

lemma proof_of_modular_mul_safety_wit_35 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_35"
  sorry

lemma proof_of_modular_mul_safety_wit_36 [modular_mul_goal_vc_proofs]: "vc.modular_mul_safety_wit_36"
  sorry

end

end
