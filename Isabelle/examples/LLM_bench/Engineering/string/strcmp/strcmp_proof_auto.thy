theory strcmp_proof_auto
  imports strcmp_goal "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: strcmp_goal.strcmp_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_strcmp_safety_wit_1 [strcmp_goal_vc_proofs]: "vc.strcmp_safety_wit_1"
  sorry

lemma proof_of_strcmp_safety_wit_2 [strcmp_goal_vc_proofs]: "vc.strcmp_safety_wit_2"
  sorry

lemma proof_of_strcmp_safety_wit_3 [strcmp_goal_vc_proofs]: "vc.strcmp_safety_wit_3"
  sorry

lemma proof_of_strcmp_safety_wit_4 [strcmp_goal_vc_proofs]: "vc.strcmp_safety_wit_4"
  sorry

lemma proof_of_strncmp_safety_wit_1 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_1"
  sorry

lemma proof_of_strncmp_safety_wit_2 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_2"
  sorry

lemma proof_of_strncmp_safety_wit_3 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_3"
  sorry

lemma proof_of_strncmp_safety_wit_4 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_4"
  sorry

lemma proof_of_strncmp_safety_wit_5 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_5"
  sorry

lemma proof_of_strncmp_safety_wit_6 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_6"
  sorry

lemma proof_of_strncmp_safety_wit_7 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_7"
  sorry

lemma proof_of_strncmp_safety_wit_8 [strcmp_goal_vc_proofs]: "vc.strncmp_safety_wit_8"
  sorry

end

end
