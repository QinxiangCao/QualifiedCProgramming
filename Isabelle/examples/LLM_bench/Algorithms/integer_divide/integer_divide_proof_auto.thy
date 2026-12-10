theory integer_divide_proof_auto
  imports integer_divide_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: integer_divide_goal.integer_divide_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_divide_safety_wit_1 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_1"
  sorry

lemma proof_of_divide_safety_wit_2 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_2"
  sorry

lemma proof_of_divide_safety_wit_3 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_3"
  sorry

lemma proof_of_divide_safety_wit_4 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_4"
  sorry

lemma proof_of_divide_safety_wit_5 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_5"
  sorry

lemma proof_of_divide_safety_wit_6 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_6"
  sorry

lemma proof_of_divide_safety_wit_7 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_7"
  sorry

lemma proof_of_divide_safety_wit_8 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_8"
  sorry

lemma proof_of_divide_safety_wit_9 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_9"
  sorry

lemma proof_of_divide_safety_wit_10 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_10"
  sorry

lemma proof_of_divide_safety_wit_11 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_11"
  sorry

lemma proof_of_divide_safety_wit_12 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_12"
  sorry

lemma proof_of_divide_safety_wit_13 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_13"
  sorry

lemma proof_of_divide_safety_wit_14 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_14"
  sorry

lemma proof_of_divide_safety_wit_15 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_15"
  sorry

lemma proof_of_divide_safety_wit_16 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_16"
  sorry

lemma proof_of_divide_safety_wit_17 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_17"
  sorry

lemma proof_of_divide_safety_wit_18 [integer_divide_goal_vc_proofs]: "vc.divide_safety_wit_18"
  sorry

lemma proof_of_divide_entail_wit_2 [integer_divide_goal_vc_proofs]: "vc.divide_entail_wit_2"
  sorry

lemma proof_of_divide_partial_solve_wit_1 [integer_divide_goal_vc_proofs]: "vc.divide_partial_solve_wit_1"
  sorry

lemma proof_of_divide_partial_solve_wit_2 [integer_divide_goal_vc_proofs]: "vc.divide_partial_solve_wit_2"
  sorry

end

end
