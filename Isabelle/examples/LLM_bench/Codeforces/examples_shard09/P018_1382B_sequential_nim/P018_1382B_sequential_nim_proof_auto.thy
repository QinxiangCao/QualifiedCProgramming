theory P018_1382B_sequential_nim_proof_auto
  imports P018_1382B_sequential_nim_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P018_1382B_sequential_nim_goal.P018_1382B_sequential_nim_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_1 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_safety_wit_6 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_6"
  sorry

lemma proof_of_solver_safety_wit_7 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_7"
  sorry

lemma proof_of_solver_safety_wit_8 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_8"
  sorry

lemma proof_of_solver_safety_wit_9 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_9"
  sorry

lemma proof_of_solver_safety_wit_10 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_safety_wit_10"
  sorry

lemma proof_of_solver_entail_wit_2 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_entail_wit_2"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P018_1382B_sequential_nim_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

end

end
