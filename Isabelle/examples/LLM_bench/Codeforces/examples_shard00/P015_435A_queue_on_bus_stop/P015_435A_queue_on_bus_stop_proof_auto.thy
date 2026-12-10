theory P015_435A_queue_on_bus_stop_proof_auto
  imports P015_435A_queue_on_bus_stop_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P015_435A_queue_on_bus_stop_goal.P015_435A_queue_on_bus_stop_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_1 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_safety_wit_6 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_6"
  sorry

lemma proof_of_solver_safety_wit_7 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_7"
  sorry

lemma proof_of_solver_safety_wit_8 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_8"
  sorry

lemma proof_of_solver_safety_wit_9 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_9"
  sorry

lemma proof_of_solver_safety_wit_10 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_10"
  sorry

lemma proof_of_solver_safety_wit_11 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_11"
  sorry

lemma proof_of_solver_safety_wit_12 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_12"
  sorry

lemma proof_of_solver_safety_wit_13 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_safety_wit_13"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

lemma proof_of_solver_partial_solve_wit_2 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_partial_solve_wit_2"
  sorry

lemma proof_of_solver_partial_solve_wit_3 [P015_435A_queue_on_bus_stop_goal_vc_proofs]: "vc.solver_partial_solve_wit_3"
  sorry

end

end
