theory linear_modular_inverse_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition PrimeForLinearInverse :: "int \<Rightarrow> bool" where
  "PrimeForLinearInverse p \<longleftrightarrow> 2 \<le> p \<and>
    (\<forall>divisor. 2 \<le> divisor \<and> divisor < p \<longrightarrow> p mod divisor \<noteq> 0)"

definition CanonicalModularInverse :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "CanonicalModularInverse p index v \<longleftrightarrow>
    0 < v \<and> v < p \<and> (\<exists>coefficient. index * v + p * coefficient = 1)"

definition ModularInversePrefix :: "int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "ModularInversePrefix p next vs \<longleftrightarrow>
    (\<forall>index. 1 \<le> index \<and> index < next \<longrightarrow>
      CanonicalModularInverse p index (Znth (index - 1) vs 0))"

lemma linear_inverse_division_facts__recurrence_core:
  assumes prime: "PrimeForLinearInverse p" and bounds: "2 \<le> i \<and> i < p"
  shows "p = (p div i) * i + p mod i \<and> 1 \<le> p div i \<and>
    (1 \<le> p mod i \<and> p mod i < i) \<and> 0 < p - p div i \<and> p - p div i < p"
proof -
  have ip: "0 < i" and pp: "0 < p" using bounds by linarith+
  have eq: "p = (p div i) * i + p mod i" by (simp add: div_mult_mod_eq)
  have rem: "0 \<le> p mod i" "p mod i < i" using ip by simp_all
  have prime_mod: "\<forall>divisor. 2 \<le> divisor \<and> divisor < p \<longrightarrow> p mod divisor \<noteq> 0"
    by (rule conjunct2[OF prime[unfolded PrimeForLinearInverse_def]])
  have nz: "p mod i \<noteq> 0" by (rule mp[OF spec[OF prime_mod, of i] bounds])
  have qn: "0 \<le> p div i" using ip pp by (simp add: pos_imp_zdiv_nonneg_iff)
  have qpos: "0 < p div i" using ip bounds by (simp add: pos_imp_zdiv_pos_iff)
  have qp: "1 \<le> p div i" using qpos by linarith
  have ilarge: "1 < i" using bounds by linarith
  have qlt: "p div i < p" by (rule int_div_less_self[OF pp ilarge])
  show ?thesis using eq rem nz qp qlt by linarith
qed

lemma linear_inverse_product_bound__recurrence_core:
  fixes p a b :: int
  assumes "2 \<le> p \<and> p \<le> 46340" "0 < a \<and> a < p" "0 < b \<and> b < p"
  shows "a * b \<le> 2147483647"
proof -
  have "a \<le> 46340" "b \<le> 46340" "0 \<le> b" using assms by linarith+
  then have "a * b \<le> (46340 :: int) * 46340" by (intro mult_mono) simp_all
  then show ?thesis by simp
qed

lemma linear_inverse_prefix_extend__recurrence_core:
  assumes prime: "PrimeForLinearInverse p" and ib: "2 \<le> i \<and> i < p"
    and q: "q = p div i" and r: "r = p mod i"
    and len: "Zlength vs = i - 1" and prefix: "ModularInversePrefix p i vs"
  shows "ModularInversePrefix p (i + 1) (vs @ [((p - q) * Znth (r - 1) vs 0) mod p])"
proof -
  have facts: "p = (p div i) * i + p mod i" "1 \<le> p div i"
    "1 \<le> p mod i" "p mod i < i" "0 < p - p div i" "p - p div i < p"
    using linear_inverse_division_facts__recurrence_core[OF prime ib] by blast+
  let ?v = "Znth (p mod i - 1) vs 0"
  let ?raw = "(p - p div i) * ?v"
  have ri: "1 \<le> p mod i \<and> p mod i < i" using facts(3,4) by (intro conjI)
  have canonical: "CanonicalModularInverse p (p mod i) ?v"
    by (rule mp[OF spec[OF prefix[unfolded ModularInversePrefix_def], of "p mod i"] ri])
  obtain coefficient where vb: "0 < ?v" "?v < p"
    and bezout: "p mod i * ?v + p * coefficient = 1"
    using canonical unfolding CanonicalModularInverse_def
    by (elim conjE exE) (rule that; assumption)
  have pp: "0 < p" using ib by linarith
  have raw_eq: "?raw = p * (?raw div p) + ?raw mod p"
    by (simp add: mult_div_mod_eq)
  have mb: "0 \<le> ?raw mod p" "?raw mod p < p" using pp by simp_all
  have rem_eq: "p mod i = p - (p div i) * i" using facts(1) by linarith
  have inv: "i * ?raw + p * (coefficient - i * ?v + ?v) = 1"
    using bezout by (simp only: rem_eq; simp_all add: algebra_simps)
  let ?c = "coefficient - i * ?v + ?v + i * (?raw div p)"
  have raw_rem: "?raw mod p = ?raw - p * (?raw div p)" using raw_eq by linarith
  have inverse: "i * (?raw mod p) + p * ?c = 1"
    using inv by (simp only: raw_rem; simp_all add: algebra_simps)
  have nonzero: "?raw mod p \<noteq> 0"
  proof
    assume "?raw mod p = 0"
    then have multiple: "p * ?c = 1" using inverse by simp
    have "1 mod p = 0" using arg_cong[OF multiple, of "\<lambda>x. x mod p"] by simp
    moreover have "1 mod p = 1"
      using conjunct1[OF prime[unfolded PrimeForLinearInverse_def]] by simp
    ultimately show False by simp
  qed
  show ?thesis
    unfolding ModularInversePrefix_def
  proof (intro allI impI)
    fix index :: int
    assume ix: "1 \<le> index \<and> index < i + 1"
    show "CanonicalModularInverse p index
      (Znth (index - 1) (vs @ [((p - q) * Znth (r - 1) vs 0) mod p]) 0)"
    proof (cases "index < i")
      case True
      have ix_old: "1 \<le> index \<and> index < i" using ix True by (intro conjI; linarith)
      have old: "CanonicalModularInverse p index (Znth (index - 1) vs 0)"
        by (rule mp[OF spec[OF prefix[unfolded ModularInversePrefix_def], of index] ix_old])
      have "0 \<le> index - 1" "index - 1 < Zlength vs" using len ix True by linarith+
      then show ?thesis by (simp add: app_Znth1 old)
    next
      case False
      have index: "index = i" using ix False by linarith
      have lookup: "Znth (index - 1) (vs @ [((p - q) * Znth (r - 1) vs 0) mod p]) 0 = ?raw mod p"
        using len index q r by (simp add: app_Znth2 Znth0_cons)
      have positive: "0 < ?raw mod p" using mb nonzero by linarith
      have witness: "\<exists>c. i * (?raw mod p) + p * c = 1"
        by (rule exI[of _ ?c], rule inverse)
      show ?thesis using positive mb(2) witness
        unfolding index CanonicalModularInverse_def
        by (simp only: lookup[unfolded index]; intro conjI; assumption)
    qed
  qed
qed

end
