theory rod_cutting_proof_auto
  imports rod_cutting_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: rod_cutting_goal.rod_cutting_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_rod_cutting_safety_wit_1 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_1"
  sorry

lemma proof_of_rod_cutting_safety_wit_2 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_2"
  sorry

lemma proof_of_rod_cutting_safety_wit_3 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_3"
  sorry

lemma proof_of_rod_cutting_safety_wit_4 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_4"
  sorry

lemma proof_of_rod_cutting_safety_wit_5 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_5"
  sorry

lemma proof_of_rod_cutting_safety_wit_7 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_7"
  sorry

lemma proof_of_rod_cutting_safety_wit_8 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_8"
  sorry

lemma proof_of_rod_cutting_safety_wit_9 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_9"
  sorry

lemma proof_of_rod_cutting_safety_wit_10 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_10"
  sorry

lemma proof_of_rod_cutting_safety_wit_11 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_11"
  sorry

lemma proof_of_rod_cutting_safety_wit_12 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_12"
  sorry

lemma proof_of_rod_cutting_safety_wit_13 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_13"
  sorry

lemma proof_of_rod_cutting_return_wit_1 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_return_wit_1"
  sorry

lemma proof_of_rod_cutting_partial_solve_wit_1 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_partial_solve_wit_1"
  sorry

lemma proof_of_rod_cutting_partial_solve_wit_2 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_partial_solve_wit_2"
  sorry

lemma proof_of_rod_cutting_partial_solve_wit_3 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_partial_solve_wit_3"
  sorry

lemma proof_of_rod_cutting_partial_solve_wit_4 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_partial_solve_wit_4"
  sorry

lemma proof_of_rod_cutting_partial_solve_wit_5 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_partial_solve_wit_5"
  sorry

end

end
