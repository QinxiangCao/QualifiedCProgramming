theory AUX_Arithmetic
  imports CompCert_Lib.Coqlib
begin

text \<open>Integer arithmetic interfaces used by the benchmark libraries.
  Remainders use Rocq Z.rem, not Z.modulo.\<close>

lemma rem_bounds:
  fixes x m :: int
  assumes "0 < m"
  shows "-m < zrem x m \<and> zrem x m < m"
  using smod_int_range[of m x] assms unfolding zrem_def by auto

lemma rem_nonneg_bounds:
  fixes x m :: int
  assumes "0 \<le> x" "0 < m"
  shows "0 \<le> zrem x m \<and> zrem x m < m"
  using assms unfolding zrem_def signed_modulo_int_def
  by (cases "x = 0") (auto simp: sgn_if)

lemma rem_eq_mod:
  fixes x m :: int
  assumes "0 \<le> x" "0 < m"
  shows "zrem x m = x mod m"
  using assms unfolding zrem_def signed_modulo_int_def
  by (cases "x = 0") (auto simp: sgn_if)

lemma bounded_product:
  fixes a b m :: int
  assumes "m \<le> 46341" "0 \<le> a \<and> a < m" "0 \<le> b \<and> b < m"
  shows "0 \<le> a*b \<and> a*b \<le> 2147483647"
proof -
  have a: "a \<le> 46340" and b: "b \<le> 46340" using assms by auto
  have "a*b \<le> 46340*46340"
    using mult_mono[OF a b] assms by simp
  then show ?thesis using assms by (auto intro: mult_nonneg_nonneg)
qed

end
