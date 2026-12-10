theory modular_mul_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "CompCert_Lib.Coqlib"
begin

definition ModularMul :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "ModularMul multiplicand multiplier modulus result \<longleftrightarrow>
    (-modulus < result \<and> result < modulus) \<and>
    modulus dvd multiplicand * multiplier - result"

definition ModularMulProgress ::
  "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "ModularMulProgress original_multiplicand original_multiplier modulus
      current_multiplicand remaining_multiplier accumulator multiplier_sign \<longleftrightarrow>
    (\<exists>quotient. original_multiplicand * original_multiplier =
      multiplier_sign * (accumulator + current_multiplicand * remaining_multiplier) + modulus * quotient)"

lemma modular_mul_progress_odd_step__odd_transition:
  assumes odd: "remaining mod 2 = 1" and modulus: "modulus \<noteq> 0"
    and progress: "ModularMulProgress original_a original_b modulus current remaining accumulator multiplier_sign"
  shows "ModularMulProgress original_a original_b modulus
    (zrem (current + current) modulus) (remaining div 2)
    (zrem (accumulator + current) modulus) multiplier_sign"
proof -
  obtain q where Q: "original_a * original_b =
    multiplier_sign * (accumulator + current * remaining) + modulus * q"
    using progress unfolding ModularMulProgress_def by blast
  have N: "remaining = 2 * (remaining div 2) + 1"
    using odd div_mult_mod_eq[of remaining 2] by linarith
  have E: "accumulator + current * remaining =
    (accumulator + current) + (current + current) * (remaining div 2)"
    by (subst (1) N) (simp add: algebra_simps)
  show ?thesis unfolding ModularMulProgress_def
  apply (rule exI[where x="q + multiplier_sign * (zquot (accumulator + current) modulus +
    zquot (current + current) modulus * (remaining div 2))"])
  unfolding Q E zrem_as_difference by (simp add: algebra_simps)
qed

lemma modular_mul_progress_even_step__even_transition:
  assumes even: "zrem remaining 2 = 0" and modulus: "modulus \<noteq> 0"
    and progress: "ModularMulProgress original_a original_b modulus current remaining accumulator multiplier_sign"
  shows "ModularMulProgress original_a original_b modulus
    (zrem (current + current) modulus) (zquot remaining 2) accumulator multiplier_sign"
proof -
  obtain q where Q: "original_a * original_b =
    multiplier_sign * (accumulator + current * remaining) + modulus * q"
    using progress unfolding ModularMulProgress_def by blast
  have N: "remaining = 2 * zquot remaining 2"
    using even zquot_rem_recompose[of remaining 2] by linarith
  have E: "accumulator + current * remaining =
    accumulator + (current + current) * zquot remaining 2"
    by (subst (1) N) (simp add: algebra_simps)
  show ?thesis unfolding ModularMulProgress_def
  apply (rule exI[where x="q + multiplier_sign * (zquot (current + current) modulus * zquot remaining 2)"])
  unfolding Q E zrem_as_difference by (simp add: algebra_simps)
qed

lemma z_rem_strict_bounds__even_transition:
  fixes "value" modulus :: int
  assumes "0 < modulus"
  shows "-modulus < zrem value modulus \<and> zrem value modulus < modulus"
proof -
  have B: "0 \<le> abs value mod modulus" "abs value mod modulus < modulus"
    using assms by simp_all
  show ?thesis
  proof (cases "value < 0")
    case True
    have "zrem value modulus = - (abs value mod modulus)"
      using True assms by (simp add: zrem_def signed_modulo_int_def)
    then show ?thesis using B by linarith
  next
    case False
    show ?thesis
    proof (cases "value = 0")
      case True
      then show ?thesis using assms by (simp add: zrem_def signed_modulo_int_def)
    next
      case nonzero: False
      have positive: "0 < value" using False nonzero by linarith
      have "zrem value modulus = abs value mod modulus"
        using positive assms by (simp add: zrem_def signed_modulo_int_def)
      then show ?thesis using B assms by linarith
    qed
  qed
qed

lemma modular_mul_progress_finish__final_result:
  assumes remaining: "remaining = 0" and multiplier_sign: "multiplier_sign = 1 \<or> multiplier_sign = -1"
    and bounds: "-modulus < accumulator \<and> accumulator < modulus"
    and progress: "ModularMulProgress original_a original_b modulus current remaining accumulator multiplier_sign"
  shows "ModularMul original_a original_b modulus (accumulator * multiplier_sign)"
proof -
  obtain q where Q: "original_a * original_b = multiplier_sign * accumulator + modulus * q"
    using progress remaining unfolding ModularMulProgress_def by auto
  have D: "modulus dvd original_a * original_b - accumulator * multiplier_sign"
    by (simp add: Q algebra_simps)
  show ?thesis using multiplier_sign bounds D unfolding ModularMul_def by auto
qed

end
