theory GraphField3D_proof_auto
  imports GraphField3D_goal "Strategy_array3.array3_strategy_proof" "Strategy_array2.array2_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: GraphField3D_goal.GraphField3D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_touch_plane_safety_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_safety_wit_1"
  sorry

lemma proof_of_touch_plane_safety_wit_2 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_safety_wit_2"
  sorry

lemma proof_of_touch_plane_safety_wit_3 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_safety_wit_3"
  sorry

lemma proof_of_touch_plane_safety_wit_4 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_safety_wit_4"
  sorry

lemma proof_of_touch_plane_safety_wit_5 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_safety_wit_5"
  sorry

lemma proof_of_touch_plane_safety_wit_6 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_safety_wit_6"
  sorry

lemma proof_of_touch_plane_safety_wit_7 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_safety_wit_7"
  sorry

lemma proof_of_touch_plane_safety_wit_8 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_safety_wit_8"
  sorry

lemma proof_of_touch_plane_entail_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_entail_wit_1"
  sorry

lemma proof_of_touch_plane_entail_wit_2 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_entail_wit_2"
  sorry

lemma proof_of_touch_plane_entail_wit_3 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_entail_wit_3"
  sorry

lemma proof_of_touch_plane_entail_wit_4 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_entail_wit_4"
  sorry

lemma proof_of_touch_plane_return_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_return_wit_1"
  sorry

lemma proof_of_touch_plane_partial_solve_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_plane_partial_solve_wit_1"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_1"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_2 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_2"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_3 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_3"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_4 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_4"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_5 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_5"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_6 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_6"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_7 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_7"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_8 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_8"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_9 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_9"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_10 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_10"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_11 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_11"
  sorry

lemma proof_of_touch_graph_direct_safety_wit_12 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_safety_wit_12"
  sorry

lemma proof_of_touch_graph_direct_entail_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_entail_wit_1"
  sorry

lemma proof_of_touch_graph_direct_entail_wit_2 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_entail_wit_2"
  sorry

lemma proof_of_touch_graph_direct_entail_wit_3 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_entail_wit_3"
  sorry

lemma proof_of_touch_graph_direct_entail_wit_4 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_entail_wit_4"
  sorry

lemma proof_of_touch_graph_direct_entail_wit_5 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_entail_wit_5"
  sorry

lemma proof_of_touch_graph_direct_entail_wit_6 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_entail_wit_6"
  sorry

lemma proof_of_touch_graph_direct_return_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_return_wit_1"
  sorry

lemma proof_of_touch_graph_direct_partial_solve_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_direct_partial_solve_wit_1"
  sorry

lemma proof_of_touch_graph_plane_safety_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_plane_safety_wit_1"
  sorry

lemma proof_of_touch_graph_plane_safety_wit_2 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_plane_safety_wit_2"
  sorry

lemma proof_of_touch_graph_plane_safety_wit_3 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_plane_safety_wit_3"
  sorry

lemma proof_of_touch_graph_plane_return_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_plane_return_wit_1"
  sorry

lemma proof_of_touch_graph_plane_partial_solve_wit_1 [GraphField3D_goal_vc_proofs]: "vc.touch_graph_plane_partial_solve_wit_1"
  sorry

end

end
