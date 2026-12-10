theory P002_1747A_two_groups_proof_lib imports P002_1747A_two_groups_goal begin

lemma prefix_step__prefix_sum:
  fixes xs :: "int list"
  assumes "0 \<le> i" "i < Zlength xs"
  shows "ListLib.sum (Positional.sublist 0 (i + 1) xs) =
    ListLib.sum (Positional.sublist 0 i xs) + Znth i xs 0"
proof -
  have ni: "nat i < length xs" using assms by (simp add: Zlength_def)
  have nxt: "nat (i+1) = Suc (nat i)" using assms by simp
  show ?thesis using ni
    by (simp add: Positional.sublist_def nxt take_Suc_conv_app_nth
      Znth_def ListLib.sum_def)
qed
end
