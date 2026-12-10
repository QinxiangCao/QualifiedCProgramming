theory P006_38A_army_proof_auto
  imports P006_38A_army_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P006_38A_army_goal.P006_38A_army_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_1 [P006_38A_army_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P006_38A_army_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P006_38A_army_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P006_38A_army_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

end

end
