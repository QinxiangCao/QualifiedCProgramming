theory AUX_NumberTheory
  imports AUX_Arithmetic "HOL-Computational_Algebra.Primes"
begin

text \<open>Selected Rocq standard-library interfaces needed by the Lean-covered
  application libraries. This is not a mirror of all of Znumtheory or ZLcm.
  HOL divisibility has the same integer witnesses as Rocq Z.divide; HOL gcd
  is the nonnegative gcd. Zis_gcd itself does not impose a sign condition.\<close>

locale AUX_Z
begin

definition Bezout :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "Bezout a b p \<longleftrightarrow> (\<exists>u v. u*a + v*b = p)"

definition lcm :: "int \<Rightarrow> int \<Rightarrow> int" where
  "lcm a b = abs (a * (b div gcd a b))"

lemma lcm_eq_native: "lcm a b = GCD.lcm a b"
  unfolding lcm_def lcm_gcd
  by (simp add: div_mult_swap)

lemma divide_lcm_l: "a dvd lcm a b"
  by (simp add: lcm_eq_native)

lemma divide_lcm_r: "b dvd lcm a b"
  by (simp add: lcm_eq_native)

lemma lcm_least: "a dvd c \<Longrightarrow> b dvd c \<Longrightarrow> lcm a b dvd c"
  by (simp add: lcm_eq_native GCD.lcm_least)

lemma lcm_1_l_nonneg: "0 \<le> n \<Longrightarrow> lcm 1 n = n"
  by (simp add: lcm_eq_native)

definition even :: "int \<Rightarrow> bool" where
  "even n \<longleftrightarrow> n mod 2 = 0"

definition odd :: "int \<Rightarrow> bool" where
  "odd n \<longleftrightarrow> n mod 2 = 1"

lemma even_spec: "even n \<longleftrightarrow> (\<exists>k. n = 2*k)"
  unfolding even_def by (auto simp: dvd_eq_mod_eq_0[symmetric] dvd_def)

lemma odd_spec: "odd n \<longleftrightarrow> (\<exists>k. n = 2*k + 1)"
  unfolding odd_def by presburger

end

locale Znumtheory
begin

inductive Zis_gcd :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  Zis_gcd_intro: "g dvd a \<Longrightarrow> g dvd b \<Longrightarrow>
    (\<And>x. x dvd a \<Longrightarrow> x dvd b \<Longrightarrow> x dvd g) \<Longrightarrow> Zis_gcd a b g"

definition rel_prime :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "rel_prime a b \<longleftrightarrow> Zis_gcd a b 1"

lemma Zis_gcd_iff:
  "Zis_gcd a b g \<longleftrightarrow> g dvd a \<and> g dvd b \<and> (\<forall>x. x dvd a \<longrightarrow> x dvd b \<longrightarrow> x dvd g)"
  by (auto intro: Zis_gcd_intro elim: Zis_gcd.cases)

lemma Zgcd_1_rel_prime: "gcd a b = 1 \<longleftrightarrow> rel_prime a b"
  unfolding rel_prime_def Zis_gcd_iff
  using gcd_unique[of "1::int" a b] by auto

lemma gcd_eq_one_bezout:
  "gcd (a::int) b = 1 \<Longrightarrow> \<exists>u v. u*a + v*b = 1"
  using bezout_int[of a b] by simp

inductive prime :: "int \<Rightarrow> bool" where
  prime_intro: "1 < p \<Longrightarrow> (\<And>n. 1 \<le> n \<and> n < p \<Longrightarrow> rel_prime n p) \<Longrightarrow> prime p"

lemma prime_ge_2: "prime p \<Longrightarrow> 2 \<le> p"
  by (auto elim: prime.cases)

definition prime' :: "int \<Rightarrow> bool" where
  "prime' p \<longleftrightarrow> 1 < p \<and> (\<forall>n. 1 < n \<and> n < p \<longrightarrow> \<not> n dvd p)"

lemma prime_eq_native: "prime p \<longleftrightarrow> Factorial_Ring.prime p"
proof
  assume p: "prime p"
  then have gt: "1 < p" and cop: "\<And>n. 1 \<le> n \<and> n < p \<Longrightarrow> gcd n p = 1"
    by (auto elim: prime.cases simp: Zgcd_1_rel_prime)
  show "Factorial_Ring.prime p"
    unfolding prime_int_iff'
  proof (intro conjI ballI notI)
    show "1 < p" by fact
    fix n assume range: "n \<in> {2..<p}" and d: "n dvd p"
    have "gcd n p = 1" using cop range by auto
    with d range show False by simp
  qed
next
  assume p: "Factorial_Ring.prime p"
  show "prime p"
  proof (rule prime_intro)
    show "1 < p" using p by (rule prime_gt_1_int)
    fix n assume n: "1 \<le> n \<and> n < p"
    have "\<not> p dvd n" using n by (auto dest: zdvd_imp_le)
    then have "coprime p n" by (rule prime_imp_coprime[OF p])
    then show "rel_prime n p"
      by (simp add: Zgcd_1_rel_prime[symmetric] coprime_iff_gcd_eq_1 gcd.commute)
  qed
qed

lemma prime_alt: "prime' p \<longleftrightarrow> prime p"
  unfolding prime'_def prime_eq_native prime_int_iff' by auto

lemma prime_divisors:
  assumes "prime p" "a dvd p"
  shows "a = -1 \<or> a = 1 \<or> a = p \<or> a = -p"
proof -
  have p: "Factorial_Ring.prime p" using assms(1) by (simp add: prime_eq_native)
  have "abs a dvd p" using assms(2) by simp
  then have "abs a = 1 \<or> abs a = p" using p
    unfolding prime_int_iff by auto
  then show ?thesis by (auto simp: abs_if split: if_splits)
qed

lemma prime_mult: "prime p \<Longrightarrow> p dvd a*b \<Longrightarrow> p dvd a \<or> p dvd b"
  unfolding prime_eq_native by (rule prime_dvd_multD)

lemma not_prime_divide:
  "1 < p \<Longrightarrow> \<not> prime p \<Longrightarrow> \<exists>n. (1 < n \<and> n < p) \<and> n dvd p"
  unfolding prime_alt[symmetric] prime'_def by blast

end

end
