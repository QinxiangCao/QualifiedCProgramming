theory branch_join_private_condition_proof_auto
  imports branch_join_private_condition_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: branch_join_private_condition_goal.branch_join_private_condition_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_f_safety_wit_1 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_1"
  sorry

lemma proof_of_f_safety_wit_2 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_2"
  sorry

lemma proof_of_f_safety_wit_3 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_3"
  sorry

lemma proof_of_f_safety_wit_4 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_4"
  sorry

lemma proof_of_f_safety_wit_5 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_5"
  sorry

lemma proof_of_f_safety_wit_6 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_6"
  sorry

lemma proof_of_f_safety_wit_7 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_7"
  sorry

lemma proof_of_f_safety_wit_8 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_8"
  sorry

lemma proof_of_f_safety_wit_9 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_9"
  sorry

lemma proof_of_f_safety_wit_10 [branch_join_private_condition_goal_vc_proofs]: "vc.f_safety_wit_10"
  sorry

lemma proof_of_f_return_wit_1 [branch_join_private_condition_goal_vc_proofs]: "vc.f_return_wit_1"
  sorry

end

end
