theory test_prime_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "HOL-Computational_Algebra.Primes"
begin

text \<open>On integers HOL prime has the positive-prime convention of Rocq
  prime_alt: integers below two, including negative primes' associates, are excluded.\<close>

lemma prime_rocq_alt:
  "prime (x::int) \<longleftrightarrow> 2 \<le> x \<and> (\<forall>n. 1 < n \<and> n < x \<longrightarrow> \<not> n dvd x)"
  by (auto simp: prime_int_iff')

lemma zrem_zero_iff_dvd:
  "Coqlib.zrem x d = 0 \<longleftrightarrow> d dvd x"
  unfolding Coqlib.zrem_def signed_modulo_int_def
  by (cases "x = 0") (auto simp: sgn_if)

definition HasFactorBetween :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "HasFactorBetween x lo hi \<longleftrightarrow> (\<exists>k. lo \<le> k \<and> k < hi \<and> k dvd x)"

lemma no_factor_between_empty:
  fixes x lo hi :: int
  assumes "hi \<le> lo"
  shows "\<not> HasFactorBetween x lo hi"
  using assms
  unfolding HasFactorBetween_def by auto

lemma has_factor_between_hit:
  fixes x lo hi d :: int
  assumes "2 \<le> d" "lo \<le> d" "d < x" "Coqlib.zrem x d = 0" "hi = d + 1"
  shows "HasFactorBetween x lo hi"
  using assms unfolding HasFactorBetween_def zrem_zero_iff_dvd by auto

lemma no_factor_between_snoc:
  fixes x lo d :: int
  assumes "2 \<le> d" "lo \<le> d" "Coqlib.zrem x d \<noteq> 0" "\<not> HasFactorBetween x lo d"
  shows "\<not> HasFactorBetween x lo (d + 1)"
  using assms unfolding HasFactorBetween_def zrem_zero_iff_dvd by (metis zless_add1_eq)

lemma prime_of_no_factor_from_2:
  fixes x :: int
  shows
  "2 \<le> x \<Longrightarrow> \<not> HasFactorBetween x 2 x \<Longrightarrow> prime x"
  unfolding prime_rocq_alt HasFactorBetween_def by (auto; linarith)

lemma not_prime_of_factor_between_2:
  fixes x :: int
  assumes factor: "HasFactorBetween x 2 x"
  shows "\<not> prime x"
proof
  assume p: "prime x"
  obtain k where k: "2 \<le> k" "k < x" "k dvd x"
    using factor unfolding HasFactorBetween_def by blast
  have "1 < k" using k(1) by linarith
  with p k show False unfolding prime_rocq_alt by blast
qed

lemma not_prime_of_mod_factor:
  fixes x d :: int
  assumes "2 \<le> d" "d < x" "Coqlib.zrem x d = 0"
  shows "\<not> prime x"
proof (rule not_prime_of_factor_between_2)
  show "HasFactorBetween x 2 x"
    using assms unfolding HasFactorBetween_def zrem_zero_iff_dvd by blast
qed

lemma not_prime_lt_2:
  fixes x :: int
  shows "x < 2 \<Longrightarrow> \<not> prime x"
  using prime_ge_2_int[of x] by linarith

lemma prime_of_no_factor_before_square:
  fixes x d :: int
  assumes x: "2 \<le> x" and d: "2 \<le> d" and square: "x < d * d"
    and none: "\<not> HasFactorBetween x 2 d"
  shows "prime x"
proof (rule prime_of_no_factor_from_2[OF x])
  show "\<not> HasFactorBetween x 2 x"
  proof
    assume "HasFactorBetween x 2 x"
    then obtain n where n: "2 \<le> n" "n < x" "n dvd x"
      unfolding HasFactorBetween_def by blast
    obtain q where eq: "x = n * q" using n(3) by (elim dvdE)
    have nd: "d \<le> n" using none n unfolding HasFactorBetween_def by fastforce
    have qp: "0 < q"
    proof (rule ccontr)
      assume "\<not> 0 < q"
      then have "n * q \<le> n * 0" using n(1) by (intro mult_left_mono) auto
      with eq x show False by simp
    qed
    have q1: "q \<noteq> 1" using n(2) eq by auto
    have q2: "2 \<le> q" using qp q1 by linarith
    have qd: "q < d"
    proof (rule ccontr)
      assume "\<not> q < d"
      then have "d * d \<le> n * q"
        using d nd by (intro mult_mono) auto
      with eq square show False by simp
    qed
    have "q dvd x" using eq by auto
    with none q2 qd show False unfolding HasFactorBetween_def by blast
  qed
qed

end
