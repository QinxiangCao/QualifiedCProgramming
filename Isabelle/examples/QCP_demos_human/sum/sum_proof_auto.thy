theory sum_proof_auto
  imports sum_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: sum_goal.sum_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("sum", "ListLib.sum")]\<close>

lemma proof_of_arr_sum_safety_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_safety_wit_1"
  sorry

lemma proof_of_arr_sum_safety_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_safety_wit_2"
  sorry

lemma proof_of_arr_sum_safety_wit_4 [sum_goal_vc_proofs]: "vc.arr_sum_safety_wit_4"
  sorry

lemma proof_of_arr_sum_safety_wit_5 [sum_goal_vc_proofs]: "vc.arr_sum_safety_wit_5"
  sorry

lemma proof_of_arr_sum_partial_solve_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_partial_solve_wit_1"
  sorry

lemma proof_of_arr_sum_do_while_safety_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_safety_wit_1"
  sorry

lemma proof_of_arr_sum_do_while_safety_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_safety_wit_2"
  sorry

lemma proof_of_arr_sum_do_while_safety_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_safety_wit_3"
  sorry

lemma proof_of_arr_sum_do_while_safety_wit_4 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_safety_wit_4"
  sorry

lemma proof_of_arr_sum_do_while_safety_wit_5 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_safety_wit_5"
  sorry

lemma proof_of_arr_sum_do_while_safety_wit_6 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_safety_wit_6"
  sorry

lemma proof_of_arr_sum_do_while_safety_wit_7 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_safety_wit_7"
  sorry

lemma proof_of_arr_sum_do_while_partial_solve_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_partial_solve_wit_1"
  sorry

lemma proof_of_arr_sum_do_while_partial_solve_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_partial_solve_wit_2"
  sorry

lemma proof_of_arr_sum_for_safety_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_for_safety_wit_1"
  sorry

lemma proof_of_arr_sum_for_safety_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_for_safety_wit_2"
  sorry

lemma proof_of_arr_sum_for_safety_wit_4 [sum_goal_vc_proofs]: "vc.arr_sum_for_safety_wit_4"
  sorry

lemma proof_of_arr_sum_for_safety_wit_5 [sum_goal_vc_proofs]: "vc.arr_sum_for_safety_wit_5"
  sorry

lemma proof_of_arr_sum_for_partial_solve_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_for_partial_solve_wit_1"
  sorry

lemma proof_of_arr_sum_which_implies_safety_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_safety_wit_1"
  sorry

lemma proof_of_arr_sum_which_implies_safety_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_safety_wit_2"
  sorry

lemma proof_of_arr_sum_which_implies_safety_wit_4 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_safety_wit_4"
  sorry

lemma proof_of_arr_sum_which_implies_safety_wit_5 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_safety_wit_5"
  sorry

lemma proof_of_arr_sum_which_implies_partial_solve_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_partial_solve_wit_1"
  sorry

lemma proof_of_arr_sum_which_implies_partial_solve_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_partial_solve_wit_2"
  sorry

lemma proof_of_arr_sum_which_implies_partial_solve_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_partial_solve_wit_3"
  sorry

lemma proof_of_arr_sum_which_implies_which_implies_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_which_implies_wit_1"
  sorry

lemma proof_of_arr_sum_update_safety_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_update_safety_wit_1"
  sorry

lemma proof_of_arr_sum_update_safety_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_update_safety_wit_2"
  sorry

lemma proof_of_arr_sum_update_safety_wit_4 [sum_goal_vc_proofs]: "vc.arr_sum_update_safety_wit_4"
  sorry

lemma proof_of_arr_sum_update_safety_wit_5 [sum_goal_vc_proofs]: "vc.arr_sum_update_safety_wit_5"
  sorry

lemma proof_of_arr_sum_update_safety_wit_6 [sum_goal_vc_proofs]: "vc.arr_sum_update_safety_wit_6"
  sorry

lemma proof_of_arr_sum_update_partial_solve_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_update_partial_solve_wit_1"
  sorry

lemma proof_of_arr_sum_update_partial_solve_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_update_partial_solve_wit_2"
  sorry

lemma proof_of_arr_sum_update_partial_solve_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_update_partial_solve_wit_3"
  sorry

lemma proof_of_arr_sum_pointer_safety_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_safety_wit_1"
  sorry

lemma proof_of_arr_sum_pointer_safety_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_safety_wit_2"
  sorry

lemma proof_of_arr_sum_pointer_safety_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_safety_wit_3"
  sorry

lemma proof_of_arr_sum_pointer_safety_wit_5 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_safety_wit_5"
  sorry

lemma proof_of_arr_sum_pointer_safety_wit_6 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_safety_wit_6"
  sorry

lemma proof_of_arr_sum_pointer_partial_solve_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_partial_solve_wit_1"
  sorry

end

end
