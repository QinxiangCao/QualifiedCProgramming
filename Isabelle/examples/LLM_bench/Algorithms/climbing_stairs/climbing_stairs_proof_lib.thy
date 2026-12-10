theory climbing_stairs_proof_lib imports climbing_stairs_goal begin

lemma next_count__loop_transition:
  fixes i prev curr :: int
  assumes "2 \<le> i"
    "climbing_stairs_lib.ClimbingStairsCount (i - 2) prev"
    "climbing_stairs_lib.ClimbingStairsCount (i - 1) curr"
  shows "climbing_stairs_lib.ClimbingStairsCount i (prev + curr)"
proof -
  have N: "0 \<le> i - 2" using assms(1) by linarith
  have C: "climbing_stairs_lib.ClimbingStairsCount ((i - 2) + 1) curr"
    using assms(3) by simp
  note R = climbing_stairs_lib.ClimbingStairsCount_next[OF N assms(2) C]
  show ?thesis using R by simp
qed
end
