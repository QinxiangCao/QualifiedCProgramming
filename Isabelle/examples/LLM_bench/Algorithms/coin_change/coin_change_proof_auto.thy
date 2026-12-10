theory coin_change_proof_auto
  imports coin_change_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: coin_change_goal.coin_change_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all"), ("greater_eq", "Orderings.greater_eq")]\<close>

lemma proof_of_coinChange_safety_wit_1 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_1"
  sorry

lemma proof_of_coinChange_safety_wit_2 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_2"
  sorry

lemma proof_of_coinChange_safety_wit_3 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_3"
  sorry

lemma proof_of_coinChange_safety_wit_4 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_4"
  sorry

lemma proof_of_coinChange_safety_wit_5 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_5"
  sorry

lemma proof_of_coinChange_safety_wit_6 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_6"
  sorry

lemma proof_of_coinChange_safety_wit_7 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_7"
  sorry

lemma proof_of_coinChange_safety_wit_8 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_8"
  sorry

lemma proof_of_coinChange_safety_wit_9 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_9"
  sorry

lemma proof_of_coinChange_safety_wit_10 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_10"
  sorry

lemma proof_of_coinChange_safety_wit_11 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_11"
  sorry

lemma proof_of_coinChange_safety_wit_12 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_12"
  sorry

lemma proof_of_coinChange_safety_wit_13 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_13"
  sorry

lemma proof_of_coinChange_safety_wit_14 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_14"
  sorry

lemma proof_of_coinChange_safety_wit_15 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_15"
  sorry

lemma proof_of_coinChange_safety_wit_16 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_16"
  sorry

lemma proof_of_coinChange_safety_wit_17 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_17"
  sorry

lemma proof_of_coinChange_safety_wit_18 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_18"
  sorry

lemma proof_of_coinChange_safety_wit_19 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_19"
  sorry

lemma proof_of_coinChange_safety_wit_20 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_20"
  sorry

lemma proof_of_coinChange_safety_wit_21 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_21"
  sorry

lemma proof_of_coinChange_safety_wit_22 [coin_change_goal_vc_proofs]: "vc.coinChange_safety_wit_22"
  sorry

lemma proof_of_coinChange_return_wit_1 [coin_change_goal_vc_proofs]: "vc.coinChange_return_wit_1"
  sorry

lemma proof_of_coinChange_partial_solve_wit_1 [coin_change_goal_vc_proofs]: "vc.coinChange_partial_solve_wit_1"
  sorry

lemma proof_of_coinChange_partial_solve_wit_2 [coin_change_goal_vc_proofs]: "vc.coinChange_partial_solve_wit_2"
  sorry

lemma proof_of_coinChange_partial_solve_wit_3 [coin_change_goal_vc_proofs]: "vc.coinChange_partial_solve_wit_3"
  sorry

lemma proof_of_coinChange_partial_solve_wit_4 [coin_change_goal_vc_proofs]: "vc.coinChange_partial_solve_wit_4"
  sorry

lemma proof_of_coinChange_partial_solve_wit_5 [coin_change_goal_vc_proofs]: "vc.coinChange_partial_solve_wit_5"
  sorry

lemma proof_of_coinChange_partial_solve_wit_6 [coin_change_goal_vc_proofs]: "vc.coinChange_partial_solve_wit_6"
  sorry

end

end
