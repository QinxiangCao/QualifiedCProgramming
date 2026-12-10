theory container_with_most_water_linear_proof_lib imports container_with_most_water_linear_goal begin

lemma height_bounds__water:
  fixes l :: "int list" and k :: int
  assumes "list_all ((\<le>) 0) l" "list_all ((\<ge>) 10000) l"
    "0 \<le> k" "k < Zlength l"
  shows "0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000"
proof -
  have n: "nat k < length l" using assms(3,4) unfolding Zlength_def by linarith
  have mem: "l ! nat k \<in> set l" by (rule nth_mem[OF n])
  show ?thesis using assms(1,2) mem n
    unfolding list_all_iff Znth_def by auto
qed

lemma product_bounds__water:
  fixes w h :: int
  assumes "0 \<le> w" "w \<le> 99999" "0 \<le> h" "h \<le> 10000"
  shows "0 \<le> w*h \<and> w*h \<le> 999990000"
proof -
  have nonneg: "0 \<le> w*h" by (rule mult_nonneg_nonneg[OF assms(1,3)])
  have "w*h \<le> 99999*10000"
    by (rule mult_mono[OF assms(2,4)]) (use assms in auto)
  then show ?thesis using nonneg by auto
qed

lemma height_bounds_best_update__water:
  fixes l :: "int list"
  assumes nn: "list_all ((\<le>) 0) l"
    and ub: "list_all ((\<ge>) 10000) l"
    and lo: "0 \<le> k" and hi: "k < Zlength l"
  shows "0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000"
proof -
  have ix: "nat k < length l" using lo hi by simp
  have mem: "l ! nat k \<in> set l" by (rule nth_mem[OF ix])
  have "0 \<le> l ! nat k \<and> l ! nat k \<le> 10000"
    using nn ub mem unfolding list_all_iff by blast
  then show ?thesis using ix unfolding Znth_def by simp
qed

lemma product_upper__water:
  fixes n left right h :: int
  assumes "n \<le> 100000" "0 \<le> left" "right < n" "left < right"
    "0 \<le> h" "h \<le> 10000"
  shows "(right-left)*h \<le> 999990000"
proof -
  have width: "right-left \<le> 99999" using assms by linarith
  have a: "(right-left)*h \<le> 99999*h"
    by (rule mult_right_mono[OF width assms(5)])
  have b: "99999*h \<le> (99999::int)*10000"
    by (rule mult_left_mono[OF assms(6)]) simp
  show ?thesis using order.trans[OF a b] by simp
qed

lemma height_bounds_unchanged__water:
  assumes lo: "list_all (\<lambda>x::int. 0 \<le> x) l"
    and hi: "list_all (\<lambda>x::int. x \<le> 10000) l"
  shows "0 \<le> Znth k l 0 \<and> Znth k l 0 \<le> 10000"
proof (cases "nat k < length l")
  case True
  have "l ! nat k \<in> set l" by (rule nth_mem[OF True])
  then show ?thesis using lo hi True unfolding list_all_iff Znth_def by auto
next
  case False then show ?thesis unfolding Znth_def by simp
qed

lemma list_nonnegative__water:
  fixes l :: "int list"
  assumes nn: "list_all (\<lambda>x. 0 \<le> x) l"
  shows "\<forall>k. 0 \<le> k \<and> k < Zlength l \<longrightarrow> 0 \<le> Znth k l 0"
proof (intro allI impI)
  fix k :: int
  assume range: "0 \<le> k \<and> k < Zlength l"
  have idx: "nat k < length l" using range unfolding Zlength_def by linarith
  have elem: "l ! nat k \<in> set l" by (rule nth_mem[OF idx])
  have "0 \<le> l ! nat k" using nn elem unfolding list_all_iff by blast
  then show "0 \<le> Znth k l 0" unfolding Znth_def using idx by simp
qed

lemma list_nonnegative_final__water:
  assumes "list_all (\<lambda>x::int. 0 \<le> x) l"
  shows "\<forall>k. 0 \<le> k \<and> k < Zlength l \<longrightarrow> 0 \<le> Znth k l 0"
  using assms unfolding list_all_iff Znth_def
  by (auto intro: nth_mem)
end
