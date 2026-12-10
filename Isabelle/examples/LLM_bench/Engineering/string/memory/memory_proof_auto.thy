theory memory_proof_auto
  imports memory_goal "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: memory_goal.memory_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_memcpy_safety_wit_1 [memory_goal_vc_proofs]: "vc.memcpy_safety_wit_1"
  sorry

lemma proof_of_memcpy_safety_wit_2 [memory_goal_vc_proofs]: "vc.memcpy_safety_wit_2"
  sorry

lemma proof_of_memcpy_safety_wit_3 [memory_goal_vc_proofs]: "vc.memcpy_safety_wit_3"
  sorry

lemma proof_of_memcpy_partial_solve_wit_1 [memory_goal_vc_proofs]: "vc.memcpy_partial_solve_wit_1"
  sorry

lemma proof_of_memcpy_partial_solve_wit_2 [memory_goal_vc_proofs]: "vc.memcpy_partial_solve_wit_2"
  sorry

lemma proof_of_memmove_safety_wit_1 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_1"
  sorry

lemma proof_of_memmove_safety_wit_2 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_2"
  sorry

lemma proof_of_memmove_safety_wit_3 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_3"
  sorry

lemma proof_of_memmove_safety_wit_4 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_4"
  sorry

lemma proof_of_memmove_safety_wit_5 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_5"
  sorry

lemma proof_of_memmove_safety_wit_6 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_6"
  sorry

lemma proof_of_memmove_safety_wit_7 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_7"
  sorry

lemma proof_of_memmove_safety_wit_8 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_8"
  sorry

lemma proof_of_memmove_safety_wit_9 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_9"
  sorry

lemma proof_of_memmove_safety_wit_10 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_10"
  sorry

lemma proof_of_memmove_safety_wit_11 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_11"
  sorry

lemma proof_of_memmove_safety_wit_12 [memory_goal_vc_proofs]: "vc.memmove_safety_wit_12"
  sorry

lemma proof_of_memmove_entail_wit_2_2 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_2_2"
  sorry

lemma proof_of_memmove_partial_solve_wit_1 [memory_goal_vc_proofs]: "vc.memmove_partial_solve_wit_1"
  sorry

lemma proof_of_memmove_partial_solve_wit_2 [memory_goal_vc_proofs]: "vc.memmove_partial_solve_wit_2"
  sorry

lemma proof_of_memmove_partial_solve_wit_3 [memory_goal_vc_proofs]: "vc.memmove_partial_solve_wit_3"
  sorry

lemma proof_of_memmove_partial_solve_wit_4 [memory_goal_vc_proofs]: "vc.memmove_partial_solve_wit_4"
  sorry

lemma proof_of_memmove_partial_solve_wit_5 [memory_goal_vc_proofs]: "vc.memmove_partial_solve_wit_5"
  sorry

lemma proof_of_memmove_partial_solve_wit_6 [memory_goal_vc_proofs]: "vc.memmove_partial_solve_wit_6"
  sorry

lemma proof_of_memmove_partial_solve_wit_7 [memory_goal_vc_proofs]: "vc.memmove_partial_solve_wit_7"
  sorry

lemma proof_of_memmove_partial_solve_wit_8 [memory_goal_vc_proofs]: "vc.memmove_partial_solve_wit_8"
  sorry

lemma proof_of_memset_safety_wit_1 [memory_goal_vc_proofs]: "vc.memset_safety_wit_1"
  sorry

lemma proof_of_memset_safety_wit_2 [memory_goal_vc_proofs]: "vc.memset_safety_wit_2"
  sorry

lemma proof_of_memset_safety_wit_3 [memory_goal_vc_proofs]: "vc.memset_safety_wit_3"
  sorry

lemma proof_of_memset_partial_solve_wit_1 [memory_goal_vc_proofs]: "vc.memset_partial_solve_wit_1"
  sorry

end

end
