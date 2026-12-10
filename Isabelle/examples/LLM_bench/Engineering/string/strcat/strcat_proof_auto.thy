theory strcat_proof_auto
  imports strcat_goal "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: strcat_goal.strcat_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_strcat_safety_wit_1 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_1"
  sorry

lemma proof_of_strcat_safety_wit_2 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_2"
  sorry

lemma proof_of_strcat_safety_wit_4 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_4"
  sorry

lemma proof_of_strcat_safety_wit_5 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_5"
  sorry

lemma proof_of_strcat_safety_wit_6 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_6"
  sorry

lemma proof_of_strcat_safety_wit_7 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_7"
  sorry

lemma proof_of_strcat_safety_wit_9 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_9"
  sorry

lemma proof_of_strcat_safety_wit_10 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_10"
  sorry

lemma proof_of_strcat_safety_wit_11 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_11"
  sorry

lemma proof_of_strcat_partial_solve_wit_1 [strcat_goal_vc_proofs]: "vc.strcat_partial_solve_wit_1"
  sorry

lemma proof_of_strcat_partial_solve_wit_2 [strcat_goal_vc_proofs]: "vc.strcat_partial_solve_wit_2"
  sorry

lemma proof_of_strncat_safety_wit_1 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_1"
  sorry

lemma proof_of_strncat_safety_wit_2 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_2"
  sorry

lemma proof_of_strncat_safety_wit_3 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_3"
  sorry

lemma proof_of_strncat_safety_wit_4 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_4"
  sorry

lemma proof_of_strncat_safety_wit_5 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_5"
  sorry

lemma proof_of_strncat_safety_wit_6 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_6"
  sorry

lemma proof_of_strncat_safety_wit_7 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_7"
  sorry

lemma proof_of_strncat_safety_wit_8 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_8"
  sorry

lemma proof_of_strncat_safety_wit_9 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_9"
  sorry

lemma proof_of_strncat_safety_wit_10 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_10"
  sorry

lemma proof_of_strncat_safety_wit_11 [strcat_goal_vc_proofs]: "vc.strncat_safety_wit_11"
  sorry

lemma proof_of_strncat_partial_solve_wit_1 [strcat_goal_vc_proofs]: "vc.strncat_partial_solve_wit_1"
  sorry

lemma proof_of_strncat_partial_solve_wit_2 [strcat_goal_vc_proofs]: "vc.strncat_partial_solve_wit_2"
  sorry

end

end
