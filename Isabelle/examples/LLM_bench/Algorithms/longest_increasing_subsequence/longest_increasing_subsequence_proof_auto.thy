theory longest_increasing_subsequence_proof_auto
  imports longest_increasing_subsequence_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: longest_increasing_subsequence_goal.longest_increasing_subsequence_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_lengthOfLIS_safety_wit_1 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_1"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_2 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_2"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_3 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_3"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_4 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_4"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_5 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_5"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_6 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_6"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_7 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_7"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_8 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_8"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_9 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_9"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_10 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_10"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_11 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_11"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_12 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_12"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_13 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_13"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_14 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_14"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_15 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_15"
  sorry

lemma proof_of_lengthOfLIS_safety_wit_16 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_safety_wit_16"
  sorry

lemma proof_of_lengthOfLIS_return_wit_1 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_return_wit_1"
  sorry

lemma proof_of_lengthOfLIS_partial_solve_wit_1 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_partial_solve_wit_1"
  sorry

lemma proof_of_lengthOfLIS_partial_solve_wit_2 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_partial_solve_wit_2"
  sorry

lemma proof_of_lengthOfLIS_partial_solve_wit_3 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_partial_solve_wit_3"
  sorry

lemma proof_of_lengthOfLIS_partial_solve_wit_4 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_partial_solve_wit_4"
  sorry

lemma proof_of_lengthOfLIS_partial_solve_wit_5 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_partial_solve_wit_5"
  sorry

lemma proof_of_lengthOfLIS_partial_solve_wit_6 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_partial_solve_wit_6"
  sorry

lemma proof_of_lengthOfLIS_partial_solve_wit_7 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_partial_solve_wit_7"
  sorry

lemma proof_of_lengthOfLIS_partial_solve_wit_8 [longest_increasing_subsequence_goal_vc_proofs]: "vc.lengthOfLIS_partial_solve_wit_8"
  sorry

end

end
