theory sll_proof_auto
  imports sll_goal "Strategy_sll.sll_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: sll_goal.sll_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("StructPredlist", "(sll_def_h_program.StructPredlist sll_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(sll_def_h_program.UndefStructPredlist sll_c_program.ProgramCEnv)"), ("StructPaddinglist", "sll_def_h_program.StructPaddinglist"), ("zero_record_list", "sll_def_h_program.zero_record_list"), ("make_record_list", "sll_def_h_program.make_record_list"), ("list_data", "sll_def_h_program.list_data"), ("list_next", "sll_def_h_program.list_next")]\<close>

lemma proof_of_length_safety_wit_1 [sll_goal_vc_proofs]: "vc.length_safety_wit_1"
  sorry

lemma proof_of_length_safety_wit_3 [sll_goal_vc_proofs]: "vc.length_safety_wit_3"
  sorry

lemma proof_of_length_entail_wit_2 [sll_goal_vc_proofs]: "vc.length_entail_wit_2"
  sorry

lemma proof_of_reverse_safety_wit_1 [sll_goal_vc_proofs]: "vc.reverse_safety_wit_1"
  sorry

lemma proof_of_reverse_entail_wit_2 [sll_goal_vc_proofs]: "vc.reverse_entail_wit_2"
  sorry

lemma proof_of_reverse_alter_style1_safety_wit_1 [sll_goal_vc_proofs]: "vc.reverse_alter_style1_safety_wit_1"
  sorry

lemma proof_of_reverse_alter_style1_entail_wit_2 [sll_goal_vc_proofs]: "vc.reverse_alter_style1_entail_wit_2"
  sorry

lemma proof_of_reverse_alter_style2_safety_wit_1 [sll_goal_vc_proofs]: "vc.reverse_alter_style2_safety_wit_1"
  sorry

lemma proof_of_reverse_alter_style2_entail_wit_2 [sll_goal_vc_proofs]: "vc.reverse_alter_style2_entail_wit_2"
  sorry

lemma proof_of_reverse_alter_style3_safety_wit_1 [sll_goal_vc_proofs]: "vc.reverse_alter_style3_safety_wit_1"
  sorry

lemma proof_of_reverse_alter_style3_entail_wit_1 [sll_goal_vc_proofs]: "vc.reverse_alter_style3_entail_wit_1"
  sorry

lemma proof_of_reverse_alter_style3_entail_wit_3 [sll_goal_vc_proofs]: "vc.reverse_alter_style3_entail_wit_3"
  sorry

lemma proof_of_append_safety_wit_1 [sll_goal_vc_proofs]: "vc.append_safety_wit_1"
  sorry

lemma proof_of_append_safety_wit_2 [sll_goal_vc_proofs]: "vc.append_safety_wit_2"
  sorry

lemma proof_of_append_entail_wit_1 [sll_goal_vc_proofs]: "vc.append_entail_wit_1"
  sorry

lemma proof_of_append_entail_wit_3 [sll_goal_vc_proofs]: "vc.append_entail_wit_3"
  sorry

lemma proof_of_append_long_safety_wit_1 [sll_goal_vc_proofs]: "vc.append_long_safety_wit_1"
  sorry

lemma proof_of_append_long_safety_wit_2 [sll_goal_vc_proofs]: "vc.append_long_safety_wit_2"
  sorry

lemma proof_of_append_long_safety_wit_3 [sll_goal_vc_proofs]: "vc.append_long_safety_wit_3"
  sorry

lemma proof_of_append_long_entail_wit_1 [sll_goal_vc_proofs]: "vc.append_long_entail_wit_1"
  sorry

lemma proof_of_append_long_entail_wit_3 [sll_goal_vc_proofs]: "vc.append_long_entail_wit_3"
  sorry

end

end
