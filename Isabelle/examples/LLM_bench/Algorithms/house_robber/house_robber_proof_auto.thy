theory house_robber_proof_auto
  imports house_robber_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: house_robber_goal.house_robber_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_rob_safety_wit_1 [house_robber_goal_vc_proofs]: "vc.rob_safety_wit_1"
  sorry

lemma proof_of_rob_safety_wit_2 [house_robber_goal_vc_proofs]: "vc.rob_safety_wit_2"
  sorry

lemma proof_of_rob_safety_wit_3 [house_robber_goal_vc_proofs]: "vc.rob_safety_wit_3"
  sorry

lemma proof_of_rob_safety_wit_5 [house_robber_goal_vc_proofs]: "vc.rob_safety_wit_5"
  sorry

lemma proof_of_rob_safety_wit_6 [house_robber_goal_vc_proofs]: "vc.rob_safety_wit_6"
  sorry

lemma proof_of_rob_safety_wit_7 [house_robber_goal_vc_proofs]: "vc.rob_safety_wit_7"
  sorry

lemma proof_of_rob_safety_wit_8 [house_robber_goal_vc_proofs]: "vc.rob_safety_wit_8"
  sorry

lemma proof_of_rob_partial_solve_wit_1 [house_robber_goal_vc_proofs]: "vc.rob_partial_solve_wit_1"
  sorry

end

end
