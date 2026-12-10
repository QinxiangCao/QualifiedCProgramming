theory multiinv_examples_proof_auto
  imports multiinv_examples_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: multiinv_examples_goal.multiinv_examples_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_example_safety_wit_1 [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_1"
  sorry

lemma proof_of_example_safety_wit_2_neq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_2_neq"
  sorry

lemma proof_of_example_safety_wit_3_neq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_3_neq"
  sorry

lemma proof_of_example_safety_wit_4_neq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_4_neq"
  sorry

lemma proof_of_example_safety_wit_5_neq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_5_neq"
  sorry

lemma proof_of_example_safety_wit_6_neq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_6_neq"
  sorry

lemma proof_of_example_safety_wit_7_neq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_7_neq"
  sorry

lemma proof_of_example_safety_wit_8_neq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_8_neq"
  sorry

lemma proof_of_example_safety_wit_9_neq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_9_neq"
  sorry

lemma proof_of_example_safety_wit_10_neq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_10_neq"
  sorry

lemma proof_of_example_safety_wit_11_eq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_11_eq"
  sorry

lemma proof_of_example_safety_wit_12_eq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_12_eq"
  sorry

lemma proof_of_example_safety_wit_13_eq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_13_eq"
  sorry

lemma proof_of_example_safety_wit_14_eq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_14_eq"
  sorry

lemma proof_of_example_safety_wit_15_eq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_15_eq"
  sorry

lemma proof_of_example_safety_wit_16_eq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_16_eq"
  sorry

lemma proof_of_example_safety_wit_17_eq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_17_eq"
  sorry

lemma proof_of_example_safety_wit_18_eq [multiinv_examples_goal_vc_proofs]: "vc.example_safety_wit_18_eq"
  sorry

lemma proof_of_example_entail_wit_1_neq [multiinv_examples_goal_vc_proofs]: "vc.example_entail_wit_1_neq"
  sorry

lemma proof_of_example_entail_wit_2_neq [multiinv_examples_goal_vc_proofs]: "vc.example_entail_wit_2_neq"
  sorry

lemma proof_of_example_entail_wit_3_eq [multiinv_examples_goal_vc_proofs]: "vc.example_entail_wit_3_eq"
  sorry

lemma proof_of_example_entail_wit_4_neq [multiinv_examples_goal_vc_proofs]: "vc.example_entail_wit_4_neq"
  sorry

lemma proof_of_example_entail_wit_5_eq [multiinv_examples_goal_vc_proofs]: "vc.example_entail_wit_5_eq"
  sorry

lemma proof_of_example_return_wit_1_eq [multiinv_examples_goal_vc_proofs]: "vc.example_return_wit_1_eq"
  sorry

lemma proof_of_unmatched_safety_wit_1_skip [multiinv_examples_goal_vc_proofs]: "vc.unmatched_safety_wit_1_skip"
  sorry

lemma proof_of_unmatched_safety_wit_2_skip [multiinv_examples_goal_vc_proofs]: "vc.unmatched_safety_wit_2_skip"
  sorry

lemma proof_of_unmatched_safety_wit_3_enter [multiinv_examples_goal_vc_proofs]: "vc.unmatched_safety_wit_3_enter"
  sorry

lemma proof_of_unmatched_safety_wit_4_enter [multiinv_examples_goal_vc_proofs]: "vc.unmatched_safety_wit_4_enter"
  sorry

lemma proof_of_unmatched_safety_wit_5_enter [multiinv_examples_goal_vc_proofs]: "vc.unmatched_safety_wit_5_enter"
  sorry

lemma proof_of_unmatched_safety_wit_6_skip [multiinv_examples_goal_vc_proofs]: "vc.unmatched_safety_wit_6_skip"
  sorry

lemma proof_of_unmatched_entail_wit_1_enter [multiinv_examples_goal_vc_proofs]: "vc.unmatched_entail_wit_1_enter"
  sorry

lemma proof_of_unmatched_return_wit_1_skip [multiinv_examples_goal_vc_proofs]: "vc.unmatched_return_wit_1_skip"
  sorry

lemma proof_of_unmatched_return_wit_2_enter [multiinv_examples_goal_vc_proofs]: "vc.unmatched_return_wit_2_enter"
  sorry

end

end
