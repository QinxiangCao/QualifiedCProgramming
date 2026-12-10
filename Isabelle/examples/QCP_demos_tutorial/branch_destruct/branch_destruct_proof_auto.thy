theory branch_destruct_proof_auto
  imports branch_destruct_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: branch_destruct_goal.branch_destruct_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_example_safety_wit_1 [branch_destruct_goal_vc_proofs]: "vc.example_safety_wit_1"
  sorry

lemma proof_of_example_safety_wit_2_Less [branch_destruct_goal_vc_proofs]: "vc.example_safety_wit_2_Less"
  sorry

lemma proof_of_example_safety_wit_3_Less25 [branch_destruct_goal_vc_proofs]: "vc.example_safety_wit_3_Less25"
  sorry

lemma proof_of_example_safety_wit_4_Less50 [branch_destruct_goal_vc_proofs]: "vc.example_safety_wit_4_Less50"
  sorry

lemma proof_of_example_safety_wit_5_Eq [branch_destruct_goal_vc_proofs]: "vc.example_safety_wit_5_Eq"
  sorry

lemma proof_of_example_safety_wit_6_Greater [branch_destruct_goal_vc_proofs]: "vc.example_safety_wit_6_Greater"
  sorry

lemma proof_of_example_return_wit_1_Less25 [branch_destruct_goal_vc_proofs]: "vc.example_return_wit_1_Less25"
  sorry

lemma proof_of_example_return_wit_2_Less50 [branch_destruct_goal_vc_proofs]: "vc.example_return_wit_2_Less50"
  sorry

lemma proof_of_example_return_wit_3_Eq [branch_destruct_goal_vc_proofs]: "vc.example_return_wit_3_Eq"
  sorry

lemma proof_of_example_return_wit_4_Greater [branch_destruct_goal_vc_proofs]: "vc.example_return_wit_4_Greater"
  sorry

end

end
