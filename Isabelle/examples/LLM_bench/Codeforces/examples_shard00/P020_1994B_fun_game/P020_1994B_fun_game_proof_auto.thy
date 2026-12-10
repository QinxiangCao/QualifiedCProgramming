theory P020_1994B_fun_game_proof_auto
  imports P020_1994B_fun_game_goal "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P020_1994B_fun_game_goal.P020_1994B_fun_game_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_solver_safety_wit_1 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_safety_wit_6 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_6"
  sorry

lemma proof_of_solver_safety_wit_7 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_7"
  sorry

lemma proof_of_solver_safety_wit_8 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_8"
  sorry

lemma proof_of_solver_safety_wit_9 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_9"
  sorry

lemma proof_of_solver_safety_wit_10 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_10"
  sorry

lemma proof_of_solver_safety_wit_11 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_11"
  sorry

lemma proof_of_solver_safety_wit_12 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_12"
  sorry

lemma proof_of_solver_safety_wit_13 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_safety_wit_13"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

lemma proof_of_solver_partial_solve_wit_2 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_partial_solve_wit_2"
  sorry

lemma proof_of_solver_partial_solve_wit_3 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_partial_solve_wit_3"
  sorry

end

end
