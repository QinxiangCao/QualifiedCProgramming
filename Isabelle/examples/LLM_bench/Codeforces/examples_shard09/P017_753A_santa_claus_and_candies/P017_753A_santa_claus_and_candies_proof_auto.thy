theory P017_753A_santa_claus_and_candies_proof_auto
  imports P017_753A_santa_claus_and_candies_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P017_753A_santa_claus_and_candies_goal.P017_753A_santa_claus_and_candies_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_1 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_safety_wit_6 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_6"
  sorry

lemma proof_of_solver_safety_wit_7 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_7"
  sorry

lemma proof_of_solver_safety_wit_8 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_8"
  sorry

lemma proof_of_solver_safety_wit_9 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_9"
  sorry

lemma proof_of_solver_safety_wit_10 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_10"
  sorry

lemma proof_of_solver_safety_wit_11 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_11"
  sorry

lemma proof_of_solver_safety_wit_12 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_12"
  sorry

lemma proof_of_solver_safety_wit_13 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_13"
  sorry

lemma proof_of_solver_safety_wit_14 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_14"
  sorry

lemma proof_of_solver_safety_wit_15 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_15"
  sorry

lemma proof_of_solver_safety_wit_17 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_safety_wit_17"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

lemma proof_of_solver_partial_solve_wit_2 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_partial_solve_wit_2"
  sorry

lemma proof_of_solver_partial_solve_wit_3 [P017_753A_santa_claus_and_candies_goal_vc_proofs]: "vc.solver_partial_solve_wit_3"
  sorry

end

end
