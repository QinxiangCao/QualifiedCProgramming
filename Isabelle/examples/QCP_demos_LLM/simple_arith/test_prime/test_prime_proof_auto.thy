theory test_prime_proof_auto
  imports test_prime_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: test_prime_goal.test_prime_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_test_prime_safety_wit_1 [test_prime_goal_vc_proofs]: "vc.test_prime_safety_wit_1"
  sorry

lemma proof_of_test_prime_safety_wit_2 [test_prime_goal_vc_proofs]: "vc.test_prime_safety_wit_2"
  sorry

lemma proof_of_test_prime_safety_wit_3 [test_prime_goal_vc_proofs]: "vc.test_prime_safety_wit_3"
  sorry

lemma proof_of_test_prime_safety_wit_4 [test_prime_goal_vc_proofs]: "vc.test_prime_safety_wit_4"
  sorry

lemma proof_of_test_prime_safety_wit_5 [test_prime_goal_vc_proofs]: "vc.test_prime_safety_wit_5"
  sorry

lemma proof_of_test_prime_safety_wit_6 [test_prime_goal_vc_proofs]: "vc.test_prime_safety_wit_6"
  sorry

lemma proof_of_test_prime_safety_wit_7 [test_prime_goal_vc_proofs]: "vc.test_prime_safety_wit_7"
  sorry

lemma proof_of_test_prime_safety_wit_8 [test_prime_goal_vc_proofs]: "vc.test_prime_safety_wit_8"
  sorry

lemma proof_of_test_prime_safety_wit_9 [test_prime_goal_vc_proofs]: "vc.test_prime_safety_wit_9"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_1 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_1"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_2 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_2"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_3 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_3"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_4 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_4"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_5 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_5"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_6 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_6"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_7 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_7"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_8 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_8"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_9 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_9"
  sorry

lemma proof_of_test_prime_sqrt_safety_wit_10 [test_prime_goal_vc_proofs]: "vc.test_prime_sqrt_safety_wit_10"
  sorry

end

end
