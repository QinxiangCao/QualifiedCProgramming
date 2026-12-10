theory P011_460A_vasya_and_socks_proof_lib imports P011_460A_vasya_and_socks_goal begin

lemma quotient_successor__transitions:
  fixes d m :: int
  assumes d: "0 \<le> d" and m: "2 \<le> m"
  shows "zquot (d+1) m = zquot d m + (if zrem (d+1) m = 0 then 1 else 0)"
proof -
  have mp: "0 < m" and one: "1 < m" using m by linarith+
  have dp: "0 \<le> d+1" using d by linarith
  have qr: "zquot d m = d div m" "zquot (d+1) m = (d+1) div m"
    using Coqlib.zquot_pos_pos[OF d mp] Coqlib.zquot_pos_pos[OF dp mp] by auto
  have rr: "zrem (d+1) m = (d+1) mod m"
    using qr(2) by (simp add: Coqlib.zrem_as_difference minus_div_mult_eq_mod)
  have r: "0 \<le> d mod m" "d mod m < m" using mp by simp_all
  have q: "(d+1) div m = d div m + (d mod m+1) div m"
    using div_add1_eq[of d 1 m] one by simp
  have re: "(d+1) mod m = (d mod m+1) mod m"
    by (simp only: mod_add_left_eq)
  show ?thesis
  proof (cases "d mod m + 1 = m")
    case True
    then show ?thesis using q qr rr re mp by simp
  next
    case False
    have lower: "0 < d mod m + 1" and upper: "d mod m + 1 < m"
      using r False by linarith+
    then show ?thesis using q qr rr re
      by (simp add: div_pos_pos_trivial mod_pos_pos_trivial)
  qed
qed

lemma positive_balance_day_bound__transitions:
  fixes d m initial :: int
  assumes d: "0 \<le> d" and m: "2 \<le> m" and initial: "initial \<le> 100"
    and active: "0 < initial + zquot d m - d"
  shows "d < 200"
proof -
  have mp: "0 < m" using m by linarith
  have q: "zquot d m = d div m" by (rule Coqlib.zquot_pos_pos[OF d mp])
  have qnonneg: "0 \<le> d div m" using d mp by (simp add: pos_imp_zdiv_nonneg_iff)
  have rnonneg: "0 \<le> d mod m" using mp by simp
  have decompose: "m * (d div m) + d mod m = d" by simp
  have product: "m * (d div m) \<le> d" using decompose rnonneg by linarith
  have "2 * (d div m) \<le> m * (d div m)"
    by (rule mult_right_mono[OF m qnonneg])
  then show ?thesis using product active initial q by linarith
qed
end
