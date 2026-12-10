theory exgcd_proof_auto
  imports exgcd_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: exgcd_goal.exgcd_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_exgcd_safety_wit_1 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_1"
  sorry

lemma proof_of_exgcd_safety_wit_2 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_2"
  sorry

lemma proof_of_exgcd_safety_wit_3 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_3"
  sorry

lemma proof_of_exgcd_safety_wit_4 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_4"
  sorry

lemma proof_of_exgcd_safety_wit_5 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_5"
  sorry

lemma proof_of_exgcd_safety_wit_6 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_6"
  sorry

lemma proof_of_exgcd_safety_wit_7 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_7"
  sorry

lemma proof_of_exgcd_safety_wit_8 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_8"
  sorry

lemma proof_of_exgcd_safety_wit_9 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_9"
  sorry

lemma proof_of_exgcd_safety_wit_10 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_10"
  sorry

lemma proof_of_exgcd_safety_wit_11 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_11"
  sorry

lemma proof_of_exgcd_safety_wit_12 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_12"
  sorry

lemma proof_of_exgcd_safety_wit_13 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_13"
  sorry

lemma proof_of_exgcd_safety_wit_14 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_14"
  sorry

lemma proof_of_exgcd_safety_wit_17 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_17"
  sorry

lemma proof_of_exgcd_safety_wit_20 [exgcd_goal_vc_proofs]: "vc.exgcd_safety_wit_20"
  sorry

lemma proof_of_exgcd_partial_solve_wit_1 [exgcd_goal_vc_proofs]: "vc.exgcd_partial_solve_wit_1"
  sorry

lemma proof_of_exgcd_partial_solve_wit_2 [exgcd_goal_vc_proofs]: "vc.exgcd_partial_solve_wit_2"
  sorry

lemma proof_of_exgcd_partial_solve_wit_3 [exgcd_goal_vc_proofs]: "vc.exgcd_partial_solve_wit_3"
  sorry

lemma proof_of_exgcd_partial_solve_wit_4 [exgcd_goal_vc_proofs]: "vc.exgcd_partial_solve_wit_4"
  sorry

end

end
