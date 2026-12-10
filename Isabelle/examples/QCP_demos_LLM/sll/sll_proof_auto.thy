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
