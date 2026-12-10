theory P002_1382A_common_subsequence_proof_auto
  imports P002_1382A_common_subsequence_goal "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P002_1382A_common_subsequence_goal.P002_1382A_common_subsequence_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_solver_safety_wit_1 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_safety_wit_6 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_6"
  sorry

lemma proof_of_solver_safety_wit_7 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_7"
  sorry

lemma proof_of_solver_safety_wit_8 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_8"
  sorry

lemma proof_of_solver_safety_wit_9 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_9"
  sorry

lemma proof_of_solver_safety_wit_10 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_safety_wit_10"
  sorry

lemma proof_of_solver_entail_wit_5 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_entail_wit_5"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

lemma proof_of_solver_partial_solve_wit_2 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_partial_solve_wit_2"
  sorry

lemma proof_of_solver_partial_solve_wit_3 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_partial_solve_wit_3"
  sorry

lemma proof_of_solver_partial_solve_wit_4 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_partial_solve_wit_4"
  sorry

lemma proof_of_solver_partial_solve_wit_5 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_partial_solve_wit_5"
  sorry

lemma proof_of_solver_partial_solve_wit_6 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_partial_solve_wit_6"
  sorry

end

end
