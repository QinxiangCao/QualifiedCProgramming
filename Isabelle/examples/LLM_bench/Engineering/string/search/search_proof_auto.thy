theory search_proof_auto
  imports search_goal "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: search_goal.search_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_memchr_safety_wit_1 [search_goal_vc_proofs]: "vc.memchr_safety_wit_1"
  sorry

lemma proof_of_memchr_safety_wit_2 [search_goal_vc_proofs]: "vc.memchr_safety_wit_2"
  sorry

lemma proof_of_memchr_safety_wit_3 [search_goal_vc_proofs]: "vc.memchr_safety_wit_3"
  sorry

lemma proof_of_memchr_safety_wit_4 [search_goal_vc_proofs]: "vc.memchr_safety_wit_4"
  sorry

lemma proof_of_memchr_entail_wit_2 [search_goal_vc_proofs]: "vc.memchr_entail_wit_2"
  sorry

lemma proof_of_memchr_partial_solve_wit_1 [search_goal_vc_proofs]: "vc.memchr_partial_solve_wit_1"
  sorry

lemma proof_of_strchr_safety_wit_1 [search_goal_vc_proofs]: "vc.strchr_safety_wit_1"
  sorry

lemma proof_of_strchr_safety_wit_2 [search_goal_vc_proofs]: "vc.strchr_safety_wit_2"
  sorry

lemma proof_of_strchr_safety_wit_3 [search_goal_vc_proofs]: "vc.strchr_safety_wit_3"
  sorry

lemma proof_of_strchr_safety_wit_4 [search_goal_vc_proofs]: "vc.strchr_safety_wit_4"
  sorry

lemma proof_of_strchr_safety_wit_5 [search_goal_vc_proofs]: "vc.strchr_safety_wit_5"
  sorry

lemma proof_of_strchr_safety_wit_6 [search_goal_vc_proofs]: "vc.strchr_safety_wit_6"
  sorry

end

end
