theory P045_569A_music_proof_auto
  imports P045_569A_music_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P045_569A_music_goal.P045_569A_music_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_safety_wit_1 [P045_569A_music_goal_vc_proofs]: "vc.solver_safety_wit_1"
  sorry

lemma proof_of_solver_safety_wit_2 [P045_569A_music_goal_vc_proofs]: "vc.solver_safety_wit_2"
  sorry

lemma proof_of_solver_safety_wit_3 [P045_569A_music_goal_vc_proofs]: "vc.solver_safety_wit_3"
  sorry

lemma proof_of_solver_safety_wit_4 [P045_569A_music_goal_vc_proofs]: "vc.solver_safety_wit_4"
  sorry

end

end
