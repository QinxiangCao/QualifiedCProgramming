theory swap_simple5_proof_auto
  imports swap_simple5_goal "Strategy_swap_simple5.swap_simple5_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: swap_simple5_goal.swap_simple5_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("StructPredint_pair", "(swap_simple5_h_program.StructPredint_pair swap_simple5_c_program.ProgramCEnv)"), ("UndefStructPredint_pair", "(swap_simple5_h_program.UndefStructPredint_pair swap_simple5_c_program.ProgramCEnv)"), ("StructPaddingint_pair", "swap_simple5_h_program.StructPaddingint_pair"), ("zero_record_int_pair", "swap_simple5_h_program.zero_record_int_pair"), ("make_record_int_pair", "swap_simple5_h_program.make_record_int_pair"), ("int_pair_a", "swap_simple5_h_program.int_pair_a"), ("int_pair_b", "swap_simple5_h_program.int_pair_b")]\<close>

lemma proof_of_swap_int_pair_entail_wit_1 [swap_simple5_goal_vc_proofs]: "vc.swap_int_pair_entail_wit_1"
  sorry

lemma proof_of_swap_int_pair_entail_wit_2 [swap_simple5_goal_vc_proofs]: "vc.swap_int_pair_entail_wit_2"
  sorry

lemma proof_of_swap_int_pair_return_wit_1 [swap_simple5_goal_vc_proofs]: "vc.swap_int_pair_return_wit_1"
  sorry

lemma proof_of_swap_int_pair2_return_wit_1 [swap_simple5_goal_vc_proofs]: "vc.swap_int_pair2_return_wit_1"
  sorry

lemma proof_of_swap_int_pair2_partial_solve_wit_1 [swap_simple5_goal_vc_proofs]: "vc.swap_int_pair2_partial_solve_wit_1"
  sorry

lemma proof_of_swap_int_pair2_partial_solve_wit_2 [swap_simple5_goal_vc_proofs]: "vc.swap_int_pair2_partial_solve_wit_2"
  sorry

lemma proof_of_swap_int_pair2_partial_solve_wit_3 [swap_simple5_goal_vc_proofs]: "vc.swap_int_pair2_partial_solve_wit_3"
  sorry

lemma proof_of_swap_int_pair2_partial_solve_wit_4 [swap_simple5_goal_vc_proofs]: "vc.swap_int_pair2_partial_solve_wit_4"
  sorry

end

end
