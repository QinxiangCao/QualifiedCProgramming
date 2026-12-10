theory P002_1747A_two_groups_proof_auto
  imports P002_1747A_two_groups_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P002_1747A_two_groups_goal.P002_1747A_two_groups_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_llabs_safety_wit_1 [P002_1747A_two_groups_goal_vc_proofs]: "vc.llabs_safety_wit_1"
  sorry

lemma proof_of_llabs_safety_wit_2 [P002_1747A_two_groups_goal_vc_proofs]: "vc.llabs_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_1 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

lemma proof_of_solver_partial_solve_wit_2 [P002_1747A_two_groups_goal_vc_proofs]: "vc.solver_partial_solve_wit_2"
  sorry

end

end
