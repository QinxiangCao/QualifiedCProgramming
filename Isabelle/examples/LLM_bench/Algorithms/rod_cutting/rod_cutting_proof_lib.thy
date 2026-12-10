theory rod_cutting_proof_lib imports rod_cutting_goal begin

lemma rod_cut_prefix_bounds_snoc__rod_cutting_all:
  fixes j best :: int and revenue :: "int list"
  assumes J: "1 \<le> j" and SIZE: "Zlength revenue = j"
    and BEST: "0 \<le> best" "best \<le> j * 1000000"
    and OLD: "\<forall>k. 0 \<le> k \<and> k < j \<longrightarrow>
      0 \<le> Znth k revenue 0 \<and> Znth k revenue 0 \<le> k * 1000000"
  shows "\<forall>k. 0 \<le> k \<and> k < j+1 \<longrightarrow>
      0 \<le> Znth k (revenue@[best]) 0 \<and> Znth k (revenue@[best]) 0 \<le> k * 1000000"
proof (intro allI impI)
  fix k assume K: "0 \<le> k \<and> k < j+1"
  show "0 \<le> Znth k (revenue@[best]) 0 \<and> Znth k (revenue@[best]) 0 \<le> k * 1000000"
  proof (cases "k < j")
    case True
    have EQ: "Znth k (revenue@[best]) 0 = Znth k revenue 0"
      by (rule app_Znth1) (use SIZE K True in auto)
    show ?thesis using OLD K True unfolding EQ by blast
  next
    case False
    have EQ: "k=j" using K False by linarith
    have AT: "Znth j (revenue@[best]) 0 = best"
    proof -
      have "Znth j (revenue@[best]) 0 = Znth (j-Zlength revenue) [best] 0"
        by (rule app_Znth2) (use SIZE in simp)
      then show ?thesis using SIZE by (simp add: Positional.Znth0_cons)
    qed
    show ?thesis using BEST unfolding EQ AT by blast
  qed
qed

lemma lookup_bounds__rod_cutting_all:
  fixes xs :: "int list"
  assumes "list_all (\<lambda>x. 0 \<le> x) xs" "list_all (\<lambda>x. x \<le> 1000000) xs"
  shows "0 \<le> Znth k xs 0 \<and> Znth k xs 0 \<le> 1000000"
  using assms unfolding Positional.Znth_def list_all_iff
  by (auto split: if_splits)

lemma candidate_bounds__rod_cutting_all:
  fixes price revenue :: "int list" and i j :: int
  assumes P: "list_all (\<lambda>x. 0 \<le> x) price" "list_all (\<lambda>x. x \<le> 1000000) price"
    and I: "1 \<le> i" "i \<le> j"
    and R: "\<forall>k. 0 \<le> k \<and> k < j \<longrightarrow> 0 \<le> Znth k revenue 0 \<and> Znth k revenue 0 \<le> k*1000000"
  shows "0 \<le> Znth i price 0 + Znth (j-i) revenue 0 \<and>
    Znth i price 0 + Znth (j-i) revenue 0 \<le> j*1000000"
proof -
  have B: "0 \<le> Znth i price 0" "Znth i price 0 \<le> 1000000"
    using lookup_bounds__rod_cutting_all[OF P, of i] by auto
  have K: "0 \<le> j-i \<and> j-i<j" using I by linarith
  have T: "0 \<le> Znth (j-i) revenue 0 \<and> Znth (j-i) revenue 0 \<le> (j-i)*1000000"
    using R K by blast
  show ?thesis using B T I by (simp add: algebra_simps; linarith)
qed
end
