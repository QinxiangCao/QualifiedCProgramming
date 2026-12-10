theory sieve_of_eratosthenes_proof_auto
  imports sieve_of_eratosthenes_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: sieve_of_eratosthenes_goal.sieve_of_eratosthenes_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solve_safety_wit_1 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_1"
  sorry

lemma proof_of_solve_safety_wit_2 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_2"
  sorry

lemma proof_of_solve_safety_wit_3 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_3"
  sorry

lemma proof_of_solve_safety_wit_4 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_4"
  sorry

lemma proof_of_solve_safety_wit_5 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_5"
  sorry

lemma proof_of_solve_safety_wit_6 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_6"
  sorry

lemma proof_of_solve_safety_wit_7 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_7"
  sorry

lemma proof_of_solve_safety_wit_8 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_8"
  sorry

lemma proof_of_solve_safety_wit_9 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_9"
  sorry

lemma proof_of_solve_safety_wit_10 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_10"
  sorry

lemma proof_of_solve_safety_wit_11 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_11"
  sorry

lemma proof_of_solve_safety_wit_12 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_12"
  sorry

lemma proof_of_solve_safety_wit_13 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_13"
  sorry

lemma proof_of_solve_safety_wit_14 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_14"
  sorry

lemma proof_of_solve_safety_wit_15 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_15"
  sorry

lemma proof_of_solve_safety_wit_16 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_16"
  sorry

lemma proof_of_solve_safety_wit_17 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_17"
  sorry

lemma proof_of_solve_safety_wit_18 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_safety_wit_18"
  sorry

lemma proof_of_solve_partial_solve_wit_1 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_partial_solve_wit_1"
  sorry

lemma proof_of_solve_partial_solve_wit_2 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_partial_solve_wit_2"
  sorry

lemma proof_of_solve_partial_solve_wit_3 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_partial_solve_wit_3"
  sorry

lemma proof_of_solve_partial_solve_wit_4 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_partial_solve_wit_4"
  sorry

lemma proof_of_solve_partial_solve_wit_5 [sieve_of_eratosthenes_goal_vc_proofs]: "vc.solve_partial_solve_wit_5"
  sorry

end

end
