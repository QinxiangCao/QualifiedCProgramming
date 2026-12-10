theory strcpy_proof_auto
  imports strcpy_goal "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: strcpy_goal.strcpy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_strcpy_safety_wit_1 [strcpy_goal_vc_proofs]: "vc.strcpy_safety_wit_1"
  sorry

lemma proof_of_strcpy_safety_wit_2 [strcpy_goal_vc_proofs]: "vc.strcpy_safety_wit_2"
  sorry

lemma proof_of_strcpy_safety_wit_3 [strcpy_goal_vc_proofs]: "vc.strcpy_safety_wit_3"
  sorry

lemma proof_of_strcpy_safety_wit_4 [strcpy_goal_vc_proofs]: "vc.strcpy_safety_wit_4"
  sorry

lemma proof_of_strcpy_safety_wit_5 [strcpy_goal_vc_proofs]: "vc.strcpy_safety_wit_5"
  sorry

lemma proof_of_strcpy_partial_solve_wit_1 [strcpy_goal_vc_proofs]: "vc.strcpy_partial_solve_wit_1"
  sorry

lemma proof_of_strcpy_partial_solve_wit_2 [strcpy_goal_vc_proofs]: "vc.strcpy_partial_solve_wit_2"
  sorry

lemma proof_of_strncpy_safety_wit_1 [strcpy_goal_vc_proofs]: "vc.strncpy_safety_wit_1"
  sorry

lemma proof_of_strncpy_safety_wit_2 [strcpy_goal_vc_proofs]: "vc.strncpy_safety_wit_2"
  sorry

lemma proof_of_strncpy_safety_wit_3 [strcpy_goal_vc_proofs]: "vc.strncpy_safety_wit_3"
  sorry

lemma proof_of_strncpy_safety_wit_4 [strcpy_goal_vc_proofs]: "vc.strncpy_safety_wit_4"
  sorry

lemma proof_of_strncpy_safety_wit_5 [strcpy_goal_vc_proofs]: "vc.strncpy_safety_wit_5"
  sorry

lemma proof_of_strncpy_safety_wit_6 [strcpy_goal_vc_proofs]: "vc.strncpy_safety_wit_6"
  sorry

lemma proof_of_strncpy_safety_wit_7 [strcpy_goal_vc_proofs]: "vc.strncpy_safety_wit_7"
  sorry

lemma proof_of_strncpy_partial_solve_wit_1 [strcpy_goal_vc_proofs]: "vc.strncpy_partial_solve_wit_1"
  sorry

lemma proof_of_strncpy_partial_solve_wit_2 [strcpy_goal_vc_proofs]: "vc.strncpy_partial_solve_wit_2"
  sorry

end

end
