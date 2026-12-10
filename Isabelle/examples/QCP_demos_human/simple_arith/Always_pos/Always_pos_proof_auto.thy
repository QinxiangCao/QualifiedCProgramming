theory Always_pos_proof_auto
  imports Always_pos_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: Always_pos_goal.Always_pos_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_Always_positive_simple_safety_wit_1 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_1"
  sorry

lemma proof_of_Always_positive_simple_safety_wit_2 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_2"
  sorry

lemma proof_of_Always_positive_simple_safety_wit_3 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_3"
  sorry

lemma proof_of_Always_positive_simple_safety_wit_4 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_4"
  sorry

lemma proof_of_Always_positive_simple_safety_wit_5 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_5"
  sorry

lemma proof_of_Always_positive_simple_safety_wit_6 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_6"
  sorry

lemma proof_of_Always_positive_simple_safety_wit_7 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_7"
  sorry

lemma proof_of_Always_positive_simple_safety_wit_8 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_8"
  sorry

lemma proof_of_Always_positive_simple_safety_wit_9 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_9"
  sorry

lemma proof_of_Always_positive_simple_safety_wit_10 [Always_pos_goal_vc_proofs]: "vc.Always_positive_simple_safety_wit_10"
  sorry

lemma proof_of_Always_positive_safety_wit_1 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_1"
  sorry

lemma proof_of_Always_positive_safety_wit_2 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_2"
  sorry

lemma proof_of_Always_positive_safety_wit_3 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_3"
  sorry

lemma proof_of_Always_positive_safety_wit_4 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_4"
  sorry

lemma proof_of_Always_positive_safety_wit_5 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_5"
  sorry

lemma proof_of_Always_positive_safety_wit_6 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_6"
  sorry

lemma proof_of_Always_positive_safety_wit_7 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_7"
  sorry

lemma proof_of_Always_positive_safety_wit_8 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_8"
  sorry

lemma proof_of_Always_positive_safety_wit_9 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_9"
  sorry

lemma proof_of_Always_positive_safety_wit_10 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_10"
  sorry

lemma proof_of_Always_positive_safety_wit_11 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_11"
  sorry

lemma proof_of_Always_positive_safety_wit_12 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_12"
  sorry

lemma proof_of_Always_positive_safety_wit_13 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_13"
  sorry

lemma proof_of_Always_positive_safety_wit_14 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_14"
  sorry

lemma proof_of_Always_positive_safety_wit_15 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_15"
  sorry

lemma proof_of_Always_positive_safety_wit_16 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_16"
  sorry

lemma proof_of_Always_positive_safety_wit_17 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_17"
  sorry

lemma proof_of_Always_positive_safety_wit_18 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_18"
  sorry

lemma proof_of_Always_positive_safety_wit_19 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_19"
  sorry

lemma proof_of_Always_positive_safety_wit_20 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_20"
  sorry

lemma proof_of_Always_positive_safety_wit_21 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_21"
  sorry

lemma proof_of_Always_positive_safety_wit_22 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_22"
  sorry

lemma proof_of_Always_positive_safety_wit_23 [Always_pos_goal_vc_proofs]: "vc.Always_positive_safety_wit_23"
  sorry

lemma proof_of_Always_positive_entail_wit_1 [Always_pos_goal_vc_proofs]: "vc.Always_positive_entail_wit_1"
  sorry

end

end
