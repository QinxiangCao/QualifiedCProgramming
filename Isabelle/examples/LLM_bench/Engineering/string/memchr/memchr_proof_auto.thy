theory memchr_proof_auto
  imports memchr_goal "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: memchr_goal.memchr_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_memchr_safety_wit_1 [memchr_goal_vc_proofs]: "vc.memchr_safety_wit_1"
  sorry

lemma proof_of_memchr_safety_wit_2 [memchr_goal_vc_proofs]: "vc.memchr_safety_wit_2"
  sorry

lemma proof_of_memchr_safety_wit_3 [memchr_goal_vc_proofs]: "vc.memchr_safety_wit_3"
  sorry

lemma proof_of_memchr_safety_wit_4 [memchr_goal_vc_proofs]: "vc.memchr_safety_wit_4"
  sorry

lemma proof_of_memchr_entail_wit_2 [memchr_goal_vc_proofs]: "vc.memchr_entail_wit_2"
  sorry

lemma proof_of_memchr_partial_solve_wit_1 [memchr_goal_vc_proofs]: "vc.memchr_partial_solve_wit_1"
  sorry

end

end
