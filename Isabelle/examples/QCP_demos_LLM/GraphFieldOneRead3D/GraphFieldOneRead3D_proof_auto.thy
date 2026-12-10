theory GraphFieldOneRead3D_proof_auto
  imports GraphFieldOneRead3D_goal "Strategy_array3.array3_strategy_proof" "Strategy_array2.array2_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: GraphFieldOneRead3D_goal.GraphFieldOneRead3D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_touch_graph_one_read_safety_wit_1 [GraphFieldOneRead3D_goal_vc_proofs]: "vc.touch_graph_one_read_safety_wit_1"
  sorry

lemma proof_of_touch_graph_one_read_safety_wit_2 [GraphFieldOneRead3D_goal_vc_proofs]: "vc.touch_graph_one_read_safety_wit_2"
  sorry

lemma proof_of_touch_graph_one_read_safety_wit_3 [GraphFieldOneRead3D_goal_vc_proofs]: "vc.touch_graph_one_read_safety_wit_3"
  sorry

lemma proof_of_touch_graph_one_read_return_wit_1 [GraphFieldOneRead3D_goal_vc_proofs]: "vc.touch_graph_one_read_return_wit_1"
  sorry

lemma proof_of_touch_graph_one_read_partial_solve_wit_1 [GraphFieldOneRead3D_goal_vc_proofs]: "vc.touch_graph_one_read_partial_solve_wit_1"
  sorry

end

end
