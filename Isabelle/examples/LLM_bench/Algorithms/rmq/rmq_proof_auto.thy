theory rmq_proof_auto
  imports rmq_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: rmq_goal.rmq_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all"), ("greater_eq", "Orderings.greater_eq")]\<close>

lemma proof_of_build_safety_wit_1 [rmq_goal_vc_proofs]: "vc.build_safety_wit_1"
  sorry

lemma proof_of_build_safety_wit_2 [rmq_goal_vc_proofs]: "vc.build_safety_wit_2"
  sorry

lemma proof_of_build_safety_wit_3 [rmq_goal_vc_proofs]: "vc.build_safety_wit_3"
  sorry

lemma proof_of_build_safety_wit_4 [rmq_goal_vc_proofs]: "vc.build_safety_wit_4"
  sorry

lemma proof_of_build_safety_wit_5 [rmq_goal_vc_proofs]: "vc.build_safety_wit_5"
  sorry

lemma proof_of_build_safety_wit_6 [rmq_goal_vc_proofs]: "vc.build_safety_wit_6"
  sorry

lemma proof_of_build_safety_wit_7 [rmq_goal_vc_proofs]: "vc.build_safety_wit_7"
  sorry

lemma proof_of_build_safety_wit_8 [rmq_goal_vc_proofs]: "vc.build_safety_wit_8"
  sorry

lemma proof_of_build_safety_wit_9 [rmq_goal_vc_proofs]: "vc.build_safety_wit_9"
  sorry

lemma proof_of_build_safety_wit_10 [rmq_goal_vc_proofs]: "vc.build_safety_wit_10"
  sorry

lemma proof_of_build_safety_wit_11 [rmq_goal_vc_proofs]: "vc.build_safety_wit_11"
  sorry

lemma proof_of_build_safety_wit_12 [rmq_goal_vc_proofs]: "vc.build_safety_wit_12"
  sorry

lemma proof_of_build_safety_wit_13 [rmq_goal_vc_proofs]: "vc.build_safety_wit_13"
  sorry

lemma proof_of_build_safety_wit_15 [rmq_goal_vc_proofs]: "vc.build_safety_wit_15"
  sorry

lemma proof_of_build_safety_wit_16 [rmq_goal_vc_proofs]: "vc.build_safety_wit_16"
  sorry

lemma proof_of_build_safety_wit_17 [rmq_goal_vc_proofs]: "vc.build_safety_wit_17"
  sorry

lemma proof_of_build_safety_wit_18 [rmq_goal_vc_proofs]: "vc.build_safety_wit_18"
  sorry

lemma proof_of_build_safety_wit_19 [rmq_goal_vc_proofs]: "vc.build_safety_wit_19"
  sorry

lemma proof_of_build_safety_wit_20 [rmq_goal_vc_proofs]: "vc.build_safety_wit_20"
  sorry

lemma proof_of_build_safety_wit_21 [rmq_goal_vc_proofs]: "vc.build_safety_wit_21"
  sorry

lemma proof_of_build_safety_wit_22 [rmq_goal_vc_proofs]: "vc.build_safety_wit_22"
  sorry

lemma proof_of_build_safety_wit_23 [rmq_goal_vc_proofs]: "vc.build_safety_wit_23"
  sorry

lemma proof_of_build_safety_wit_24 [rmq_goal_vc_proofs]: "vc.build_safety_wit_24"
  sorry

lemma proof_of_build_safety_wit_25 [rmq_goal_vc_proofs]: "vc.build_safety_wit_25"
  sorry

lemma proof_of_build_safety_wit_26 [rmq_goal_vc_proofs]: "vc.build_safety_wit_26"
  sorry

lemma proof_of_build_safety_wit_27 [rmq_goal_vc_proofs]: "vc.build_safety_wit_27"
  sorry

lemma proof_of_build_safety_wit_28 [rmq_goal_vc_proofs]: "vc.build_safety_wit_28"
  sorry

lemma proof_of_build_safety_wit_29 [rmq_goal_vc_proofs]: "vc.build_safety_wit_29"
  sorry

lemma proof_of_build_safety_wit_30 [rmq_goal_vc_proofs]: "vc.build_safety_wit_30"
  sorry

lemma proof_of_build_safety_wit_31 [rmq_goal_vc_proofs]: "vc.build_safety_wit_31"
  sorry

lemma proof_of_build_safety_wit_33 [rmq_goal_vc_proofs]: "vc.build_safety_wit_33"
  sorry

lemma proof_of_build_safety_wit_34 [rmq_goal_vc_proofs]: "vc.build_safety_wit_34"
  sorry

lemma proof_of_build_safety_wit_35 [rmq_goal_vc_proofs]: "vc.build_safety_wit_35"
  sorry

lemma proof_of_build_entail_wit_1 [rmq_goal_vc_proofs]: "vc.build_entail_wit_1"
  sorry

lemma proof_of_build_entail_wit_2 [rmq_goal_vc_proofs]: "vc.build_entail_wit_2"
  sorry

lemma proof_of_build_partial_solve_wit_1 [rmq_goal_vc_proofs]: "vc.build_partial_solve_wit_1"
  sorry

lemma proof_of_build_partial_solve_wit_2 [rmq_goal_vc_proofs]: "vc.build_partial_solve_wit_2"
  sorry

lemma proof_of_build_partial_solve_wit_3 [rmq_goal_vc_proofs]: "vc.build_partial_solve_wit_3"
  sorry

lemma proof_of_build_partial_solve_wit_4 [rmq_goal_vc_proofs]: "vc.build_partial_solve_wit_4"
  sorry

lemma proof_of_build_partial_solve_wit_5 [rmq_goal_vc_proofs]: "vc.build_partial_solve_wit_5"
  sorry

lemma proof_of_build_partial_solve_wit_6 [rmq_goal_vc_proofs]: "vc.build_partial_solve_wit_6"
  sorry

lemma proof_of_build_partial_solve_wit_7 [rmq_goal_vc_proofs]: "vc.build_partial_solve_wit_7"
  sorry

lemma proof_of_query_safety_wit_1 [rmq_goal_vc_proofs]: "vc.query_safety_wit_1"
  sorry

lemma proof_of_query_safety_wit_2 [rmq_goal_vc_proofs]: "vc.query_safety_wit_2"
  sorry

lemma proof_of_query_safety_wit_3 [rmq_goal_vc_proofs]: "vc.query_safety_wit_3"
  sorry

lemma proof_of_query_safety_wit_4 [rmq_goal_vc_proofs]: "vc.query_safety_wit_4"
  sorry

lemma proof_of_query_safety_wit_5 [rmq_goal_vc_proofs]: "vc.query_safety_wit_5"
  sorry

lemma proof_of_query_safety_wit_6 [rmq_goal_vc_proofs]: "vc.query_safety_wit_6"
  sorry

lemma proof_of_query_safety_wit_7 [rmq_goal_vc_proofs]: "vc.query_safety_wit_7"
  sorry

lemma proof_of_query_safety_wit_8 [rmq_goal_vc_proofs]: "vc.query_safety_wit_8"
  sorry

lemma proof_of_query_safety_wit_9 [rmq_goal_vc_proofs]: "vc.query_safety_wit_9"
  sorry

lemma proof_of_query_safety_wit_10 [rmq_goal_vc_proofs]: "vc.query_safety_wit_10"
  sorry

lemma proof_of_query_safety_wit_11 [rmq_goal_vc_proofs]: "vc.query_safety_wit_11"
  sorry

lemma proof_of_query_safety_wit_12 [rmq_goal_vc_proofs]: "vc.query_safety_wit_12"
  sorry

lemma proof_of_query_safety_wit_13 [rmq_goal_vc_proofs]: "vc.query_safety_wit_13"
  sorry

lemma proof_of_query_safety_wit_14 [rmq_goal_vc_proofs]: "vc.query_safety_wit_14"
  sorry

lemma proof_of_query_safety_wit_15 [rmq_goal_vc_proofs]: "vc.query_safety_wit_15"
  sorry

lemma proof_of_query_safety_wit_16 [rmq_goal_vc_proofs]: "vc.query_safety_wit_16"
  sorry

lemma proof_of_query_safety_wit_17 [rmq_goal_vc_proofs]: "vc.query_safety_wit_17"
  sorry

lemma proof_of_query_safety_wit_18 [rmq_goal_vc_proofs]: "vc.query_safety_wit_18"
  sorry

lemma proof_of_query_partial_solve_wit_1 [rmq_goal_vc_proofs]: "vc.query_partial_solve_wit_1"
  sorry

lemma proof_of_query_partial_solve_wit_2 [rmq_goal_vc_proofs]: "vc.query_partial_solve_wit_2"
  sorry

end

end
