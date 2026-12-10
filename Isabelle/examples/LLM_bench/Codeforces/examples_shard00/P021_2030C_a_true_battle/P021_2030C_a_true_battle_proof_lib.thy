theory P021_2030C_a_true_battle_proof_lib imports P021_2030C_a_true_battle_goal begin

lemma Znth_append_left__all:
  assumes "0 \<le> i" "i < Zlength xs"
  shows "Znth i (xs @ ys) d = Znth i xs d"
proof -
  have B: "nat i < length xs" using assms by simp
  show ?thesis using B by (simp add: Znth_def nth_append)
qed
end
