theory majority_element_proof_auto
  imports majority_element_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: majority_element_goal.majority_element_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_majorityElement_safety_wit_1 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_1"
  sorry

lemma proof_of_majorityElement_safety_wit_2 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_2"
  sorry

lemma proof_of_majorityElement_safety_wit_3 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_3"
  sorry

lemma proof_of_majorityElement_safety_wit_4 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_4"
  sorry

lemma proof_of_majorityElement_safety_wit_5 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_5"
  sorry

lemma proof_of_majorityElement_safety_wit_6 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_6"
  sorry

lemma proof_of_majorityElement_safety_wit_7 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_7"
  sorry

lemma proof_of_majorityElement_safety_wit_8 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_8"
  sorry

lemma proof_of_majorityElement_safety_wit_9 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_9"
  sorry

lemma proof_of_majorityElement_safety_wit_10 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_10"
  sorry

lemma proof_of_majorityElement_safety_wit_11 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_11"
  sorry

lemma proof_of_majorityElement_safety_wit_12 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_12"
  sorry

lemma proof_of_majorityElement_safety_wit_13 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_13"
  sorry

lemma proof_of_majorityElement_safety_wit_14 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_14"
  sorry

lemma proof_of_majorityElement_safety_wit_15 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_15"
  sorry

lemma proof_of_majorityElement_safety_wit_16 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_16"
  sorry

lemma proof_of_majorityElement_safety_wit_17 [majority_element_goal_vc_proofs]: "vc.majorityElement_safety_wit_17"
  sorry

lemma proof_of_majorityElement_partial_solve_wit_1 [majority_element_goal_vc_proofs]: "vc.majorityElement_partial_solve_wit_1"
  sorry

lemma proof_of_majorityElement_partial_solve_wit_2 [majority_element_goal_vc_proofs]: "vc.majorityElement_partial_solve_wit_2"
  sorry

lemma proof_of_majorityElement_partial_solve_wit_3 [majority_element_goal_vc_proofs]: "vc.majorityElement_partial_solve_wit_3"
  sorry

end

end
