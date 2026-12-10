theory P008_26A_almost_prime_proof_auto
  imports P008_26A_almost_prime_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P008_26A_almost_prime_goal.P008_26A_almost_prime_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("In", "List.ListMem"), ("NoDup", "List.distinct")]\<close>

lemma proof_of_solver_safety_wit_1 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_safety_wit_6 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_6"
  sorry

lemma proof_of_solver_safety_wit_7 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_7"
  sorry

lemma proof_of_solver_safety_wit_8 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_8"
  sorry

lemma proof_of_solver_safety_wit_9 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_9"
  sorry

lemma proof_of_solver_safety_wit_10 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_10"
  sorry

lemma proof_of_solver_safety_wit_11 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_11"
  sorry

lemma proof_of_solver_safety_wit_12 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_12"
  sorry

lemma proof_of_solver_safety_wit_13 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_13"
  sorry

lemma proof_of_solver_safety_wit_14 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_14"
  sorry

lemma proof_of_solver_safety_wit_15 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_15"
  sorry

lemma proof_of_solver_safety_wit_16 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_16"
  sorry

lemma proof_of_solver_safety_wit_17 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_17"
  sorry

lemma proof_of_solver_safety_wit_18 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_safety_wit_18"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

lemma proof_of_solver_partial_solve_wit_2 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_partial_solve_wit_2"
  sorry

lemma proof_of_solver_partial_solve_wit_3 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_partial_solve_wit_3"
  sorry

lemma proof_of_solver_partial_solve_wit_4 [P008_26A_almost_prime_goal_vc_proofs]: "vc.solver_partial_solve_wit_4"
  sorry

end

end
