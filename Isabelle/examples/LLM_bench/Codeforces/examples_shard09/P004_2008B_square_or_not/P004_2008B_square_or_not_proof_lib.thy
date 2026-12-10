theory P004_2008B_square_or_not_proof_lib imports P004_2008B_square_or_not_goal begin

lemma row_index_bound__loop_bounds:
  fixes i j r :: int
  assumes "i < r" "1 <= r" "j < r"
  shows "i * r + j < r * r"
proof -
  have step: "(i + 1) * r <= r * r"
    by (rule mult_right_mono; use assms in linarith)
  have "i * r + r <= r * r"
    using step by (simp add: algebra_simps)
  then show ?thesis using assms(3) by linarith
qed

lemma square_positive_unique__square_results:
  fixes q r :: int
  assumes "1 \<le> q" "1 \<le> r" "q*q = r*r"
  shows "q = r"
proof -
  have "(q-r)*(q+r) = 0" using assms(3) by (simp add: algebra_simps)
  moreover have "q+r \<noteq> 0" using assms(1,2) by linarith
  ultimately show ?thesis by auto
qed

lemma square_point__square_results:
  assumes B: "BeautifulFlat q q bits"
    and L: "Zlength bits = r*r" and R: "1 \<le> r"
    and I: "0 \<le> i" "i < r" and J: "0 \<le> j" "j < r"
  shows "(OnBorder r r i j \<and> Znth (i*r+j) bits 0 = 49) \<or>
    (\<not> OnBorder r r i j \<and> Znth (i*r+j) bits 0 = 48)"
proof -
  have Q: "1 \<le> q" "Zlength bits = q*q"
    using B unfolding BeautifulFlat_def by auto
  have E: "q = r"
    by (rule square_positive_unique__square_results[OF Q(1) R]) (use Q(2) L in linarith)
  show ?thesis using B I J unfolding E BeautifulFlat_def by blast
qed

lemma mismatch_spec__square_results:
  assumes L: "Zlength bits = r*r" and R: "1 \<le> r"
    and I: "0 \<le> i" "i < r" and J: "0 \<le> j" "j < r"
    and M: "(OnBorder r r i j \<and> Znth (i*r+j) bits 0 \<noteq> 49) \<or>
      (\<not> OnBorder r r i j \<and> Znth (i*r+j) bits 0 \<noteq> 48)"
  shows "Spec bits 0"
proof -
  have "\<not> (\<exists>q. BeautifulFlat q q bits)"
  proof
    assume "\<exists>q. BeautifulFlat q q bits"
    then obtain q where B: "BeautifulFlat q q bits" by blast
    note P = square_point__square_results[OF B L R I J]
    show False using P M by blast
  qed
  then show ?thesis unfolding Spec_def by simp
qed

lemma no_square_between__square_results:
  fixes r n q :: int
  assumes "0 \<le> r" "r*r < n" "n < (r+1)*(r+1)" "0 \<le> q" "q*q = n"
  shows False
proof (cases "q \<le> r")
  case True
  have "q*q \<le> r*r" using mult_mono[OF True True assms(1) assms(4)] .
  then show False using assms by linarith
next
  case False
  have rq: "r+1 \<le> q" using False by linarith
  have "(r+1)*(r+1) \<le> q*q"
    using mult_mono[OF rq rq assms(4)] assms(1) by simp
  then show False using assms by linarith
qed

lemma prefix_step__square_migration:
  fixes j :: int and P :: "int \<Rightarrow> bool"
  assumes old: "\<forall>y. 0 \<le> y \<and> y < j \<longrightarrow> P y"
    and cell: "P j"
  shows "\<forall>y. 0 \<le> y \<and> y < j + 1 \<longrightarrow> P y"
proof (intro allI impI)
  fix y assume bound: "0 \<le> y \<and> y < j + 1"
  show "P y"
  proof (cases "y < j")
    case True then show ?thesis using old bound by blast
  next
    case False
    have "y = j" using bound False by linarith
    then show ?thesis using cell by simp
  qed
qed

end
