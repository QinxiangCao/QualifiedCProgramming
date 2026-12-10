theory P010_48A_rock_paper_scissors_proof_auto
  imports P010_48A_rock_paper_scissors_goal "Strategy_string.string_strategy_proof" "Strategy_array2.array2_strategy_proof" "Strategy_array2_char.array2_char_strategy_proof" "Strategy_array2_ext.array2_ext_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P010_48A_rock_paper_scissors_goal.P010_48A_rock_paper_scissors_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_beats_safety_wit_1 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_1"
  sorry

lemma proof_of_beats_safety_wit_2 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_2"
  sorry

lemma proof_of_beats_safety_wit_3 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_3"
  sorry

lemma proof_of_beats_safety_wit_4 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_4"
  sorry

lemma proof_of_beats_safety_wit_5 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_5"
  sorry

lemma proof_of_beats_safety_wit_6 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_6"
  sorry

lemma proof_of_beats_safety_wit_7 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_7"
  sorry

lemma proof_of_beats_safety_wit_8 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_8"
  sorry

lemma proof_of_beats_safety_wit_9 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_9"
  sorry

lemma proof_of_beats_safety_wit_10 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_10"
  sorry

lemma proof_of_beats_safety_wit_11 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_11"
  sorry

lemma proof_of_beats_safety_wit_12 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_12"
  sorry

lemma proof_of_beats_safety_wit_13 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_13"
  sorry

lemma proof_of_beats_safety_wit_14 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_safety_wit_14"
  sorry

lemma proof_of_beats_partial_solve_wit_1 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_partial_solve_wit_1"
  sorry

lemma proof_of_beats_partial_solve_wit_2 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.beats_partial_solve_wit_2"
  sorry

lemma proof_of_solver_safety_wit_1 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

lemma proof_of_solver_safety_wit_5 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_5"
  sorry

lemma proof_of_solver_safety_wit_6 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_6"
  sorry

lemma proof_of_solver_safety_wit_7 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_7"
  sorry

lemma proof_of_solver_safety_wit_8 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_8"
  sorry

lemma proof_of_solver_safety_wit_9 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_9"
  sorry

lemma proof_of_solver_safety_wit_10 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_10"
  sorry

lemma proof_of_solver_safety_wit_11 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_11"
  sorry

lemma proof_of_solver_safety_wit_12 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_12"
  sorry

lemma proof_of_solver_safety_wit_13 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_13"
  sorry

lemma proof_of_solver_safety_wit_14 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_14"
  sorry

lemma proof_of_solver_safety_wit_15 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_15"
  sorry

lemma proof_of_solver_safety_wit_16 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_16"
  sorry

lemma proof_of_solver_safety_wit_17 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_17"
  sorry

lemma proof_of_solver_safety_wit_18 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_18"
  sorry

lemma proof_of_solver_safety_wit_19 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_19"
  sorry

lemma proof_of_solver_safety_wit_20 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_safety_wit_20"
  sorry

lemma proof_of_solver_entail_wit_2_1 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  sorry

lemma proof_of_solver_entail_wit_2_2 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  sorry

lemma proof_of_solver_partial_solve_wit_1 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_partial_solve_wit_1"
  sorry

lemma proof_of_solver_partial_solve_wit_2 [P010_48A_rock_paper_scissors_goal_vc_proofs]: "vc.solver_partial_solve_wit_2"
  sorry

end

end
