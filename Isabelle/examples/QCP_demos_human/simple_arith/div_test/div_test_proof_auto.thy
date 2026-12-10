theory div_test_proof_auto
  imports div_test_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: div_test_goal.div_test_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_div_test_safety_wit_1 [div_test_goal_vc_proofs]: "vc.div_test_safety_wit_1"
  sorry

lemma proof_of_div_test_safety_wit_2 [div_test_goal_vc_proofs]: "vc.div_test_safety_wit_2"
  sorry

lemma proof_of_div_test_safety_wit_3 [div_test_goal_vc_proofs]: "vc.div_test_safety_wit_3"
  sorry

lemma proof_of_div_test_safety_wit_4 [div_test_goal_vc_proofs]: "vc.div_test_safety_wit_4"
  sorry

lemma proof_of_div_test_safety_wit_5 [div_test_goal_vc_proofs]: "vc.div_test_safety_wit_5"
  sorry

lemma proof_of_div_test_safety_wit_6 [div_test_goal_vc_proofs]: "vc.div_test_safety_wit_6"
  sorry

end

end
