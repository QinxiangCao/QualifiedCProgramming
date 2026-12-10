theory zero_one_knapsack_proof_auto
  imports zero_one_knapsack_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: zero_one_knapsack_goal.zero_one_knapsack_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_zeroOneKnapsack_safety_wit_1 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_1"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_2 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_2"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_3 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_3"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_4 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_4"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_5 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_5"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_6 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_6"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_7 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_7"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_8 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_8"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_9 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_9"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_10 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_10"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_11 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_11"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_12 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_12"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_13 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_13"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_14 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_14"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_15 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_15"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_16 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_16"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_17 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_17"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_18 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_18"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_19 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_19"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_20 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_20"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_21 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_21"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_23 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_23"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_24 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_24"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_25 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_25"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_26 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_26"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_27 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_27"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_28 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_28"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_29 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_29"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_30 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_30"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_31 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_31"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_32 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_32"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_33 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_33"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_34 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_34"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_35 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_35"
  sorry

lemma proof_of_zeroOneKnapsack_safety_wit_36 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_36"
  sorry

lemma proof_of_zeroOneKnapsack_return_wit_1 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_return_wit_1"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_1 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_1"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_2 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_2"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_3 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_3"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_4 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_4"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_5 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_5"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_6 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_6"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_7 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_7"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_8 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_8"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_9 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_9"
  sorry

lemma proof_of_zeroOneKnapsack_partial_solve_wit_10 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_partial_solve_wit_10"
  sorry

end

end
