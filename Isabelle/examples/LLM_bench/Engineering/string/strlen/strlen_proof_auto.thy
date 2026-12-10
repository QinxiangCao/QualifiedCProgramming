theory strlen_proof_auto
  imports strlen_goal "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: strlen_goal.strlen_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_strlen_safety_wit_1 [strlen_goal_vc_proofs]: "vc.strlen_safety_wit_1"
  sorry

lemma proof_of_strlen_safety_wit_2 [strlen_goal_vc_proofs]: "vc.strlen_safety_wit_2"
  sorry

lemma proof_of_strlen_safety_wit_3 [strlen_goal_vc_proofs]: "vc.strlen_safety_wit_3"
  sorry

lemma proof_of_strlen_safety_wit_4 [strlen_goal_vc_proofs]: "vc.strlen_safety_wit_4"
  sorry

end

end
