theory climbing_stairs_proof_auto
  imports climbing_stairs_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: climbing_stairs_goal.climbing_stairs_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_climbStairs_safety_wit_1 [climbing_stairs_goal_vc_proofs]: "vc.climbStairs_safety_wit_1"
  sorry

lemma proof_of_climbStairs_safety_wit_2 [climbing_stairs_goal_vc_proofs]: "vc.climbStairs_safety_wit_2"
  sorry

lemma proof_of_climbStairs_safety_wit_3 [climbing_stairs_goal_vc_proofs]: "vc.climbStairs_safety_wit_3"
  sorry

lemma proof_of_climbStairs_safety_wit_5 [climbing_stairs_goal_vc_proofs]: "vc.climbStairs_safety_wit_5"
  sorry

lemma proof_of_climbStairs_safety_wit_6 [climbing_stairs_goal_vc_proofs]: "vc.climbStairs_safety_wit_6"
  sorry

end

end
