theory P012_1326A_bad_ugly_numbers_proof_auto
  imports P012_1326A_bad_ugly_numbers_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P012_1326A_bad_ugly_numbers_goal.P012_1326A_bad_ugly_numbers_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_1 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_safety_wit_6 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_6"
  sorry

lemma proof_of_solver_safety_wit_7 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_7"
  sorry

lemma proof_of_solver_safety_wit_8 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_8"
  sorry

lemma proof_of_solver_safety_wit_9 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_9"
  sorry

lemma proof_of_solver_safety_wit_10 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_safety_wit_10"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

lemma proof_of_solver_partial_solve_wit_2 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_partial_solve_wit_2"
  sorry

lemma proof_of_solver_partial_solve_wit_3 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_partial_solve_wit_3"
  sorry

end

end
