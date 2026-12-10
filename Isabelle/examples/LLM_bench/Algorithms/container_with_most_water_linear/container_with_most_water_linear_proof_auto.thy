theory container_with_most_water_linear_proof_auto
  imports container_with_most_water_linear_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: container_with_most_water_linear_goal.container_with_most_water_linear_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_maxAreaLinear_safety_wit_1 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_1"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_2 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_2"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_3 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_3"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_4 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_4"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_5 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_5"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_6 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_6"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_7 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_7"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_8 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_8"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_9 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_9"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_12 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_12"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_13 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_13"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_14 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_14"
  sorry

lemma proof_of_maxAreaLinear_safety_wit_15 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_safety_wit_15"
  sorry

lemma proof_of_maxAreaLinear_partial_solve_wit_1 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_partial_solve_wit_1"
  sorry

lemma proof_of_maxAreaLinear_partial_solve_wit_2 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_partial_solve_wit_2"
  sorry

lemma proof_of_maxAreaLinear_partial_solve_wit_3 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_partial_solve_wit_3"
  sorry

lemma proof_of_maxAreaLinear_partial_solve_wit_4 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_partial_solve_wit_4"
  sorry

lemma proof_of_maxAreaLinear_partial_solve_wit_5 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_partial_solve_wit_5"
  sorry

lemma proof_of_maxAreaLinear_partial_solve_wit_6 [container_with_most_water_linear_goal_vc_proofs]: "vc.maxAreaLinear_partial_solve_wit_6"
  sorry

end

end
