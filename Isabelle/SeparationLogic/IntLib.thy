theory IntLib
  imports "./Support/Integer_Representation" AUXLib.int_auto
begin

unbundle bit_operations_syntax

abbreviation INT_MIN :: int where "INT_MIN \<equiv> -2147483648"
abbreviation INT_MAX :: int where "INT_MAX \<equiv> 2147483647"
abbreviation UINT_MAX :: int where "UINT_MAX \<equiv> 4294967295"
abbreviation INT64_MIN :: int where "INT64_MIN \<equiv> -9223372036854775808"
abbreviation INT64_MAX :: int where "INT64_MAX \<equiv> 9223372036854775807"
abbreviation UINT64_MAX :: int where "UINT64_MAX \<equiv> 18446744073709551615"
abbreviation Zabs :: "int \<Rightarrow> int" where "Zabs \<equiv> abs"
abbreviation Zgcd :: "int \<Rightarrow> int \<Rightarrow> int" where "Zgcd \<equiv> gcd"

bundle simplec_int_notation
begin
notation zrem (infixl "%" 70)
end

definition pow2 :: "int \<Rightarrow> int" where
  "pow2 n = zpow 2 n"

definition unsigned_last_nbits :: "int \<Rightarrow> int \<Rightarrow> int" where
  "unsigned_last_nbits x n = x mod pow2 n"

definition signed_last_nbits :: "int \<Rightarrow> int \<Rightarrow> int" where
  "signed_last_nbits x n =
    (let v = unsigned_last_nbits x n
     in if v < pow2 (n - 1) then v else v - pow2 n)"

locale Int128
begin

definition min_signed :: int where "min_signed = - (2 ^ 127)"
definition max_signed :: int where "max_signed = 2 ^ 127 - 1"
definition max_unsigned :: int where "max_unsigned = 2 ^ 128 - 1"

end

lemma pow2_nonnegative: "0 \<le> pow2 n"
  by (auto simp: pow2_def zpow_def)

lemma pow2_positive:
  assumes "0 \<le> n"
  shows "0 < pow2 n"
  using assms by (simp add: pow2_def zpow_def)

lemma pow2_double_predecessor:
  assumes "0 < n"
  shows "pow2 n = 2 * pow2 (n-1)"
proof -
  have exponent: "nat n = Suc (nat (n-1))"
    using assms by simp
  have predecessor_nonnegative: "0 \<le> n-1"
    using assms by presburger
  have n_not_negative: "\<not> n < 0" using assms by linarith
  have predecessor_not_negative: "\<not> n-1 < 0"
    using predecessor_nonnegative by linarith
  have n_not_below_one: "\<not> n < 1" using assms by presburger
  show ?thesis
    unfolding pow2_def zpow_def exponent power_Suc
    by (simp add: mult.commute n_not_negative predecessor_not_negative
        n_not_below_one)
qed

lemma pow2_mono:
  assumes "0 \<le> n" "n \<le> m"
  shows "pow2 n \<le> pow2 m"
proof -
  have n_nonnegative: "\<not> n < 0" using assms by linarith
  have m_nonnegative: "\<not> m < 0" using assms by linarith
  have exponent_order: "nat n \<le> nat m" using assms by simp
  show ?thesis unfolding pow2_def zpow_def
    using power_increasing[OF exponent_order, of "2::int"]
    by (simp add: n_nonnegative m_nonnegative)
qed

lemma pow2_strict_mono:
  assumes "0 \<le> n" "n < m"
  shows "pow2 n < pow2 m"
proof -
  have n_nonnegative: "\<not> n < 0" using assms by linarith
  have m_nonnegative: "\<not> m < 0" using assms by linarith
  have exponent_order: "nat n < nat m" using assms by simp
  show ?thesis unfolding pow2_def zpow_def
    using power_strict_increasing[OF exponent_order, of "2::int"]
    by (simp add: n_nonnegative m_nonnegative)
qed

lemma pow2_dvd:
  assumes "0 \<le> n" "n \<le> m"
  shows "pow2 n dvd pow2 m"
proof -
  have n_nonnegative: "\<not> n < 0" using assms by linarith
  have m_nonnegative: "\<not> m < 0" using assms by linarith
  have exponent_order: "nat n \<le> nat m" using assms by simp
  show ?thesis unfolding pow2_def zpow_def
    using le_imp_power_dvd[OF exponent_order, of "2::int"]
    by (simp add: n_nonnegative m_nonnegative)
qed

lemma pow2_two_p: "pow2 n = two_p n"
  by (simp add: pow2_def zpow_def two_p_def)

lemma pow2_two_power_nat:
  assumes "0 \<le> n"
  shows "pow2 n = two_power_nat (nat n)"
  using assms
  by (simp add: pow2_def zpow_def two_power_nat_def)

lemma modulo_add_modulus_of_negative:
  fixes modulus x :: int
  assumes "0 < modulus" "x < 0" "-modulus \<le> x"
  shows "x mod modulus = x + modulus"
proof -
  have shifted_lower: "0 \<le> x+modulus" using assms by linarith
  have shifted_upper: "x+modulus < modulus" using assms by linarith
  have shifted: "0 \<le> x+modulus \<and> x+modulus < modulus"
    using shifted_lower shifted_upper by blast
  have "x mod modulus = (x+modulus) mod modulus" by simp
  also have "... = x+modulus"
    by (rule mod_pos_pos_trivial[OF shifted[THEN conjunct1]
          shifted[THEN conjunct2]])
  finally show ?thesis .
qed

lemma Zland_land:
  fixes x y c :: int
  shows "(x AND y) AND c = (x AND c) AND (y AND c)"
  by (rule bit_eqI) (auto simp: bit_and_iff)

lemma Byte_cast_correct:
  "Byte.eqm x (unsigned_last_nbits x 8)"
  by (simp add: Byte_eqm_mod Byte.modulus_def unsigned_last_nbits_def
      pow2_def zpow_def)

lemma UByte_cast_correct:
  "Byte.eqm x (signed_last_nbits x 8)"
  by (auto simp: Byte_eqm_mod Byte.modulus_def signed_last_nbits_def
      unsigned_last_nbits_def pow2_def zpow_def Let_def mod_simps)

lemma Int_cast_correct:
  assumes "Int.min_signed \<le> x" "x \<le> Int.max_signed"
  shows "Int.cast_unsigned x = unsigned_last_nbits x 32"
  by (simp add: Int.cast_unsigned_def Int.modulus_def
      unsigned_last_nbits_def pow2_def zpow_def)

lemma UInt_cast_correct:
  assumes "0 \<le> x" "x \<le> Int.max_unsigned"
  shows "Int.cast_signed x = signed_last_nbits x 32"
  by (simp add: Int.cast_signed_def Int.cast_unsigned_def Int.half_modulus_def
      Int.modulus_def signed_last_nbits_def unsigned_last_nbits_def
      pow2_def zpow_def Let_def)

lemma Int64_cast_correct:
  assumes "Int64.min_signed \<le> x" "x \<le> Int64.max_signed"
  shows "Int64.cast_unsigned x = unsigned_last_nbits x 64"
  by (simp add: Int64.cast_unsigned_def Int64.modulus_def
      unsigned_last_nbits_def pow2_def zpow_def)

lemma UInt64_cast_correct:
  assumes "0 \<le> x" "x \<le> Int64.max_unsigned"
  shows "Int64.cast_signed x = signed_last_nbits x 64"
  by (simp add: Int64.cast_signed_def Int64.cast_unsigned_def Int64.half_modulus_def
      Int64.modulus_def signed_last_nbits_def unsigned_last_nbits_def
      pow2_def zpow_def Let_def)

lemma unsigned_last_nbits_mod:
  "unsigned_last_nbits x n = x mod pow2 n"
  by (simp add: unsigned_last_nbits_def)

lemma unsigned_last_nbits_8_range:
  "0 \<le> unsigned_last_nbits x 8 \<and> unsigned_last_nbits x 8 < 256"
  by (simp add: unsigned_last_nbits_def pow2_def zpow_def)

lemma signed_last_nbits_8_range:
  "-128 \<le> signed_last_nbits x 8 \<and> signed_last_nbits x 8 < 128"
  using unsigned_last_nbits_8_range[of x]
  by (auto simp: signed_last_nbits_def pow2_def zpow_def Let_def)

lemma unsigned_Lastnbits_mod_correct:
  assumes "0 < n"
  shows "x mod pow2 n = unsigned_last_nbits x n mod pow2 n"
  using assms
  by (simp add: unsigned_last_nbits_def pow2_def zpow_def)

lemma signed_Lastnbits_mod_correct:
  assumes "0 < n"
  shows "x mod pow2 n = signed_last_nbits x n mod pow2 n"
  using assms
  by (auto simp: signed_last_nbits_def unsigned_last_nbits_def
      pow2_def zpow_def Let_def mod_simps)

lemma unsigned_Lastnbits_range:
  assumes "0 < n"
  shows "0 \<le> unsigned_last_nbits x n \<and>
    unsigned_last_nbits x n < pow2 n"
  using assms pow2_positive[of n]
  by (simp add: unsigned_last_nbits_def)

lemma signed_Lastnbits_range:
  assumes "0 < n"
  shows "- pow2 (n-1) \<le> signed_last_nbits x n \<and>
    signed_last_nbits x n < pow2 (n-1)"
proof -
  let ?u = "unsigned_last_nbits x n"
  have urange: "0 \<le> ?u \<and> ?u < pow2 n"
    by (rule unsigned_Lastnbits_range[OF assms])
  have half_positive: "0 < pow2 (n-1)"
    by (rule pow2_positive) (use assms in simp)
  have double: "pow2 n = 2 * pow2 (n-1)"
    by (rule pow2_double_predecessor[OF assms])
  show ?thesis
    unfolding signed_last_nbits_def Let_def
    using urange half_positive double by auto
qed

lemma unsigned_last_nbits_eq:
  assumes "0 \<le> x" "x < pow2 n"
  shows "unsigned_last_nbits x n = x"
  using assms by (simp add: unsigned_last_nbits_def)

lemma unsigned_last_nbits_take_bit:
  assumes "0 \<le> n"
  shows "unsigned_last_nbits x n = take_bit (nat n) x"
  using assms
  by (simp add: unsigned_last_nbits_def pow2_def zpow_def take_bit_eq_mod)

lemma unsigned_last_nbits_eqmod:
  assumes "0 < n"
  shows "Zbits.eqmod (pow2 n) (unsigned_last_nbits x n) x"
proof -
  have positive: "0 < pow2 n" by (rule pow2_positive) (use assms in simp)
  have "Zbits.eqmod (pow2 n) x (x mod pow2 n)"
    by (rule Zbits.eqmod_mod[OF positive])
  then show ?thesis
    unfolding unsigned_last_nbits_def by (rule Zbits.eqmod_sym)
qed

lemma unsigned_last_nbits_cong:
  assumes "0 < n" "Zbits.eqmod (pow2 n) x y"
  shows "unsigned_last_nbits x n = unsigned_last_nbits y n"
  using Zbits.eqmod_mod_eq[OF pow2_positive[of n] assms(2)] assms(1)
  by (simp add: unsigned_last_nbits_def)

lemma signed_last_nbits_eqmod:
  assumes "0 < n"
  shows "Zbits.eqmod (pow2 n) (signed_last_nbits x n) x"
proof -
  let ?u = "unsigned_last_nbits x n"
  have unsigned_related: "Zbits.eqmod (pow2 n) ?u x"
    by (rule unsigned_last_nbits_eqmod[OF assms])
  show ?thesis
  proof (cases "?u < pow2 (n-1)")
    case True
    then show ?thesis
      using unsigned_related by (simp add: signed_last_nbits_def Let_def)
  next
    case False
    have shifted: "Zbits.eqmod (pow2 n) (?u - pow2 n) ?u"
      unfolding Zbits.eqmod_def
      by (intro exI[of _ "-1"]) simp
    have "Zbits.eqmod (pow2 n) (?u - pow2 n) x"
      by (rule Zbits.eqmod_trans[OF shifted unsigned_related])
    with False show ?thesis
      by (simp add: signed_last_nbits_def Let_def)
  qed
qed

lemma signed_last_nbits_cong:
  assumes "0 < n" "Zbits.eqmod (pow2 n) x y"
  shows "signed_last_nbits x n = signed_last_nbits y n"
proof -
  have unsigned:
      "unsigned_last_nbits x n = unsigned_last_nbits y n"
    by (rule unsigned_last_nbits_cong[OF assms])
  show ?thesis by (simp add: signed_last_nbits_def Let_def unsigned)
qed

lemma signed_last_nbits_eq:
  assumes positive: "0 < n"
    and range: "- pow2 (n-1) \<le> x" "x < pow2 (n-1)"
  shows "signed_last_nbits x n = x"
proof (cases "x < 0")
  case False
  have unsigned: "unsigned_last_nbits x n = x"
  proof (rule unsigned_last_nbits_eq)
    show "0 \<le> x" using False by simp
    have "pow2 (n-1) < pow2 n"
      by (rule pow2_strict_mono; use positive in simp)
    with range show "x < pow2 n" by linarith
  qed
  show ?thesis using False range unsigned
    by (simp add: signed_last_nbits_def Let_def)
next
  case True
  have double: "pow2 n = 2 * pow2 (n-1)"
    by (rule pow2_double_predecessor[OF positive])
  have shifted_range: "0 \<le> x + pow2 n \<and> x + pow2 n < pow2 n"
    using range True double pow2_positive[of "n-1"] positive by auto
  have modulo: "x mod pow2 n = x + pow2 n"
  proof -
    have "x mod pow2 n = (x + pow2 n) mod pow2 n" by simp
    also have "... = x + pow2 n"
      by (rule mod_pos_pos_trivial[OF
            shifted_range[THEN conjunct1]
            shifted_range[THEN conjunct2]])
    finally show ?thesis .
  qed
  have threshold: "\<not> x + pow2 n < pow2 (n-1)"
    using range double by linarith
  show ?thesis using modulo threshold
    by (simp add: signed_last_nbits_def unsigned_last_nbits_def Let_def)
qed

lemma Int_signed_eq:
  assumes "Int.min_signed \<le> x" "x \<le> Int.max_signed"
  shows "x = signed_last_nbits x 32"
  using signed_last_nbits_eq[of 32 x] assms
  by (simp add: pow2_def zpow_def Int.min_signed_def Int.max_signed_def
      Int.half_modulus_def Int.modulus_def)

lemma UInt_unsigned_eq:
  assumes "0 \<le> x" "x \<le> Int.max_unsigned"
  shows "x = unsigned_last_nbits x 32"
  using unsigned_last_nbits_eq[of x 32] assms
  by (simp add: pow2_def zpow_def Int.max_unsigned_def Int.modulus_def)

lemma Int64_signed_eq:
  assumes "Int64.min_signed \<le> x" "x \<le> Int64.max_signed"
  shows "x = signed_last_nbits x 64"
  using signed_last_nbits_eq[of 64 x] assms
  by (simp add: pow2_def zpow_def Int64.min_signed_def Int64.max_signed_def
      Int64.half_modulus_def Int64.modulus_def)

lemma UInt64_unsigned_eq:
  assumes "0 \<le> x" "x \<le> Int64.max_unsigned"
  shows "x = unsigned_last_nbits x 64"
  using unsigned_last_nbits_eq[of x 64] assms
  by (simp add: pow2_def zpow_def Int64.max_unsigned_def Int64.modulus_def)

lemma unsigned_unsigned_add_l:
  assumes "0 < n"
  shows "unsigned_last_nbits (unsigned_last_nbits x n + y) n =
    unsigned_last_nbits (x + y) n"
  using assms by (simp add: unsigned_last_nbits_def pow2_def zpow_def mod_add_left_eq)

lemma unsigned_unsigned_add_r:
  assumes "0 < n"
  shows "unsigned_last_nbits (x + unsigned_last_nbits y n) n =
    unsigned_last_nbits (x + y) n"
  using assms by (simp add: unsigned_last_nbits_def pow2_def zpow_def mod_add_right_eq)

lemma unsigned_unsigned_sub_l:
  assumes "0 < n"
  shows "unsigned_last_nbits (unsigned_last_nbits x n - y) n =
    unsigned_last_nbits (x - y) n"
  using assms
  by (simp add: unsigned_last_nbits_def pow2_def zpow_def
      mod_simps mod_add_eq mod_mult_eq)

lemma unsigned_unsigned_sub_r:
  assumes "0 < n"
  shows "unsigned_last_nbits (x - unsigned_last_nbits y n) n =
    unsigned_last_nbits (x - y) n"
  using assms
  by (simp add: unsigned_last_nbits_def pow2_def zpow_def
      mod_simps mod_add_eq mod_mult_eq)

lemma unsigned_unsigned_mul_l:
  assumes "0 < n"
  shows "unsigned_last_nbits (unsigned_last_nbits x n * y) n =
    unsigned_last_nbits (x * y) n"
  using assms by (simp add: unsigned_last_nbits_def pow2_def zpow_def mod_mult_left_eq)

lemma unsigned_unsigned_mul_r:
  assumes "0 < n"
  shows "unsigned_last_nbits (x * unsigned_last_nbits y n) n =
    unsigned_last_nbits (x * y) n"
  using assms by (simp add: unsigned_last_nbits_def pow2_def zpow_def mod_mult_right_eq)

lemma unsigned_unsigned_mul_l_add_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (unsigned_last_nbits x n * y + z) n =
    unsigned_last_nbits (x * y + z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (unsigned_last_nbits x n * y + z) (x*y+z)"
    by (rule Zbits.eqmod_add[OF
          Zbits.eqmod_mult[OF unsigned_last_nbits_eqmod[OF assms]
            Zbits.eqmod_refl]
          Zbits.eqmod_refl])
qed

lemma unsigned_unsigned_mul_r_add_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (x * unsigned_last_nbits y n + z) n =
    unsigned_last_nbits (x * y + z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (x * unsigned_last_nbits y n + z) (x*y+z)"
    by (rule Zbits.eqmod_add[OF
          Zbits.eqmod_mult[OF Zbits.eqmod_refl
            unsigned_last_nbits_eqmod[OF assms]]
          Zbits.eqmod_refl])
qed

lemma unsigned_unsigned_add_mul_l_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (x + unsigned_last_nbits y n * z) n =
    unsigned_last_nbits (x + y * z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (x + unsigned_last_nbits y n*z) (x+y*z)"
    by (rule Zbits.eqmod_add[OF Zbits.eqmod_refl
          Zbits.eqmod_mult[OF unsigned_last_nbits_eqmod[OF assms] Zbits.eqmod_refl]])
qed

lemma unsigned_unsigned_add_mul_r_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (x + y * unsigned_last_nbits z n) n =
    unsigned_last_nbits (x + y * z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (x + y*unsigned_last_nbits z n) (x+y*z)"
    by (rule Zbits.eqmod_add[OF Zbits.eqmod_refl
          Zbits.eqmod_mult[OF Zbits.eqmod_refl unsigned_last_nbits_eqmod[OF assms]]])
qed

lemma unsigned_unsigned_sub_mul_l_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (x - unsigned_last_nbits y n * z) n =
    unsigned_last_nbits (x - y * z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (x - unsigned_last_nbits y n*z) (x-y*z)"
    by (rule Zbits.eqmod_sub[OF Zbits.eqmod_refl
          Zbits.eqmod_mult[OF unsigned_last_nbits_eqmod[OF assms] Zbits.eqmod_refl]])
qed

lemma unsigned_unsigned_sub_mul_r_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (x - y * unsigned_last_nbits z n) n =
    unsigned_last_nbits (x - y * z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (x - y*unsigned_last_nbits z n) (x-y*z)"
    by (rule Zbits.eqmod_sub[OF Zbits.eqmod_refl
          Zbits.eqmod_mult[OF Zbits.eqmod_refl unsigned_last_nbits_eqmod[OF assms]]])
qed

lemma unsigned_unsigned_mul_l_sub_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (unsigned_last_nbits x n * y - z) n =
    unsigned_last_nbits (x * y - z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (unsigned_last_nbits x n*y-z) (x*y-z)"
    by (rule Zbits.eqmod_sub[OF
          Zbits.eqmod_mult[OF unsigned_last_nbits_eqmod[OF assms]
            Zbits.eqmod_refl]
          Zbits.eqmod_refl])
qed

lemma unsigned_unsigned_mul_r_sub_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (x * unsigned_last_nbits y n - z) n =
    unsigned_last_nbits (x * y - z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (x*unsigned_last_nbits y n-z) (x*y-z)"
    by (rule Zbits.eqmod_sub[OF
          Zbits.eqmod_mult[OF Zbits.eqmod_refl
            unsigned_last_nbits_eqmod[OF assms]]
          Zbits.eqmod_refl])
qed

lemma unsigned_unsigned_mul_l_mul_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (unsigned_last_nbits x n * y * z) n =
    unsigned_last_nbits (x * y * z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (unsigned_last_nbits x n*y*z) (x*y*z)"
    by (rule Zbits.eqmod_mult[OF
          Zbits.eqmod_mult[OF unsigned_last_nbits_eqmod[OF assms]
            Zbits.eqmod_refl]
          Zbits.eqmod_refl])
qed

lemma unsigned_unsigned_mul_r_mul_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (x * unsigned_last_nbits y n * z) n =
    unsigned_last_nbits (x * (y * z)) n"
  unfolding mult.assoc[symmetric]
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (x*unsigned_last_nbits y n*z) (x*y*z)"
    by (rule Zbits.eqmod_mult[OF
          Zbits.eqmod_mult[OF Zbits.eqmod_refl
            unsigned_last_nbits_eqmod[OF assms]]
          Zbits.eqmod_refl])
qed

lemma unsigned_unsigned_add_l_sub_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (unsigned_last_nbits x n + y - z) n =
    unsigned_last_nbits (x + y - z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (unsigned_last_nbits x n+y-z) (x+y-z)"
    by (rule Zbits.eqmod_sub[OF
          Zbits.eqmod_add[OF unsigned_last_nbits_eqmod[OF assms]
            Zbits.eqmod_refl]
          Zbits.eqmod_refl])
qed

lemma unsigned_unsigned_add_r_sub_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (x + unsigned_last_nbits y n - z) n =
    unsigned_last_nbits (x + (y - z)) n"
  unfolding add_diff_eq
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (x+unsigned_last_nbits y n-z) (x+y-z)"
    by (rule Zbits.eqmod_sub[OF
          Zbits.eqmod_add[OF Zbits.eqmod_refl
            unsigned_last_nbits_eqmod[OF assms]]
          Zbits.eqmod_refl])
qed

lemma unsigned_unsigned_add_l_add_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (unsigned_last_nbits x n + y + z) n =
    unsigned_last_nbits (x + y + z) n"
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (unsigned_last_nbits x n+y+z) (x+y+z)"
    by (rule Zbits.eqmod_add[OF
          Zbits.eqmod_add[OF unsigned_last_nbits_eqmod[OF assms]
            Zbits.eqmod_refl]
          Zbits.eqmod_refl])
qed

lemma unsigned_unsigned_add_r_add_other:
  assumes "0 < n"
  shows "unsigned_last_nbits (x + unsigned_last_nbits y n + z) n =
    unsigned_last_nbits (x + (y + z)) n"
  unfolding add.assoc[symmetric]
proof (rule unsigned_last_nbits_cong[OF assms])
  show "Zbits.eqmod (pow2 n) (x+unsigned_last_nbits y n+z) (x+y+z)"
    by (rule Zbits.eqmod_add[OF
          Zbits.eqmod_add[OF Zbits.eqmod_refl
            unsigned_last_nbits_eqmod[OF assms]]
          Zbits.eqmod_refl])
qed

lemma unsigned_revolutive:
  assumes "0 < n"
  shows "unsigned_last_nbits (unsigned_last_nbits x n) n = unsigned_last_nbits x n"
  using assms by (simp add: unsigned_last_nbits_def pow2_def zpow_def)

lemma Pow2Mod_less:
  assumes "0 \<le> n" "0 \<le> m" "n \<le> m"
  shows "x mod pow2 n = (x mod pow2 m) mod pow2 n"
proof -
  have "(x mod pow2 m) mod pow2 n = x mod pow2 n"
    by (rule mod_mod_cancel[OF pow2_dvd[OF assms(1,3)]])
  then show ?thesis by simp
qed

lemma Pow2Mod_greater:
  assumes "0 \<le> n" "0 \<le> m" "m \<le> n"
  shows "x mod pow2 m = (x mod pow2 m) mod pow2 n"
proof -
  have modulus_positive: "0 < pow2 m" by (rule pow2_positive[OF assms(2)])
  have value_range: "0 \<le> x mod pow2 m \<and> x mod pow2 m < pow2 m"
    using modulus_positive by simp
  have modulus_order: "pow2 m \<le> pow2 n"
    by (rule pow2_mono[OF assms(2,3)])
  have "(x mod pow2 m) mod pow2 n = x mod pow2 m"
    by (rule mod_pos_pos_trivial)
      (use value_range modulus_order in auto)
  then show ?thesis by simp
qed

lemma unsigned_revolutive_less:
  assumes "0 < n" "0 < m" "n \<le> m"
  shows "unsigned_last_nbits (unsigned_last_nbits x m) n =
    unsigned_last_nbits x n"
  using Pow2Mod_less[of n m x] assms
  by (simp add: unsigned_last_nbits_def)

lemma unsigned_revolutive_greater:
  assumes "0 < n" "0 < m" "m \<le> n"
  shows "unsigned_last_nbits (unsigned_last_nbits x m) n =
    unsigned_last_nbits x m"
  using Pow2Mod_greater[of n m x] assms
  by (simp add: unsigned_last_nbits_def)

lemma signed_revolutive:
  assumes "0 < n"
  shows "signed_last_nbits (signed_last_nbits x n) n =
    signed_last_nbits x n"
  by (rule signed_last_nbits_cong[OF assms
        signed_last_nbits_eqmod[OF assms]])

lemma Pow2Mod_zero:
  assumes "0 \<le> n" "0 \<le> m" "n \<le> m"
  shows "pow2 m mod pow2 n = 0"
  using pow2_dvd[OF assms(1,3)]
  by (simp add: dvd_eq_mod_eq_0)

lemma Pow2Mod_self:
  assumes "0 \<le> n" "0 \<le> m" "m < n"
  shows "pow2 m mod pow2 n = pow2 m"
  by (rule mod_pos_pos_trivial)
    (use pow2_positive[OF assms(2)] pow2_strict_mono[OF assms(2,3)] in auto)

lemma signed_revolutive_less:
  assumes "0 < n" "0 < m" "n \<le> m"
  shows "signed_last_nbits (signed_last_nbits x m) n =
    signed_last_nbits x n"
proof (rule signed_last_nbits_cong[OF assms(1)])
  have divides: "pow2 n dvd pow2 m"
    by (rule pow2_dvd; use assms in simp)
  show "Zbits.eqmod (pow2 n) (signed_last_nbits x m) x"
    by (rule Zbits.eqmod_divides[OF signed_last_nbits_eqmod[OF assms(2)]
          divides])
qed

lemma signed_revolutive_greater:
  assumes "0 < n" "0 < m" "m < n"
  shows "signed_last_nbits (signed_last_nbits x m) n =
    signed_last_nbits x m"
proof (rule signed_last_nbits_eq[OF assms(1)])
  have source_range:
      "-pow2 (m-1) \<le> signed_last_nbits x m \<and>
       signed_last_nbits x m < pow2 (m-1)"
    by (rule signed_Lastnbits_range[OF assms(2)])
  have widths: "pow2 (m-1) \<le> pow2 (n-1)"
    by (rule pow2_mono; use assms in presburger)
  show "-pow2 (n-1) \<le> signed_last_nbits x m"
    using source_range widths by linarith
  show "signed_last_nbits x m < pow2 (n-1)"
    using source_range widths by linarith
qed

lemma signed_unsigned_revolutive:
  assumes "0 < n"
  shows "signed_last_nbits (unsigned_last_nbits x n) n =
    signed_last_nbits x n"
  by (rule signed_last_nbits_cong[OF assms
        unsigned_last_nbits_eqmod[OF assms]])

lemma signed_unsigned_revolutive_less:
  assumes "0 < n" "0 < m" "n \<le> m"
  shows "signed_last_nbits (unsigned_last_nbits x m) n =
    signed_last_nbits x n"
proof (rule signed_last_nbits_cong[OF assms(1)])
  have divides: "pow2 n dvd pow2 m"
    by (rule pow2_dvd; use assms in simp)
  show "Zbits.eqmod (pow2 n) (unsigned_last_nbits x m) x"
    by (rule Zbits.eqmod_divides[OF unsigned_last_nbits_eqmod[OF assms(2)]
          divides])
qed

lemma signed_unsigned_revolutive_greater:
  assumes "0 < n" "0 < m" "m < n"
  shows "signed_last_nbits (unsigned_last_nbits x m) n =
    unsigned_last_nbits x m"
proof (rule signed_last_nbits_eq[OF assms(1)])
  have source_range:
      "0 \<le> unsigned_last_nbits x m \<and>
       unsigned_last_nbits x m < pow2 m"
    by (rule unsigned_Lastnbits_range[OF assms(2)])
  have width: "pow2 m \<le> pow2 (n-1)"
    by (rule pow2_mono; use assms in presburger)
  show "-pow2 (n-1) \<le> unsigned_last_nbits x m"
    using source_range pow2_positive[of "n-1"] assms by auto
  show "unsigned_last_nbits x m < pow2 (n-1)"
    using source_range width by linarith
qed

lemma unsigned_signed_revolutive:
  assumes "0 < n"
  shows "unsigned_last_nbits (signed_last_nbits x n) n =
    unsigned_last_nbits x n"
  by (rule unsigned_last_nbits_cong[OF assms
        signed_last_nbits_eqmod[OF assms]])

lemma unsigned_signed_revolutive_less:
  assumes "0 < n" "0 < m" "n \<le> m"
  shows "unsigned_last_nbits (signed_last_nbits x m) n =
    unsigned_last_nbits x n"
proof (rule unsigned_last_nbits_cong[OF assms(1)])
  have divides: "pow2 n dvd pow2 m"
    by (rule pow2_dvd; use assms in simp)
  show "Zbits.eqmod (pow2 n) (signed_last_nbits x m) x"
    by (rule Zbits.eqmod_divides[OF signed_last_nbits_eqmod[OF assms(2)]
          divides])
qed

lemma signed_eq_unsigned_of_nonnegative:
  assumes "0 < n" "0 \<le> signed_last_nbits x n"
  shows "signed_last_nbits x n = unsigned_last_nbits x n"
proof -
  have range: "unsigned_last_nbits x n < pow2 n"
    using unsigned_Lastnbits_range[OF assms(1)] by blast
  show ?thesis
  proof (cases "unsigned_last_nbits x n < pow2 (n-1)")
    case True
    then show ?thesis by (simp add: signed_last_nbits_def Let_def)
  next
    case False
    have signed_value: "signed_last_nbits x n =
        unsigned_last_nbits x n - pow2 n"
      using False by (simp add: signed_last_nbits_def Let_def)
    have "signed_last_nbits x n < 0" using signed_value range by linarith
    with assms(2) show ?thesis by linarith
  qed
qed

lemma signed_eq_unsigned_minus_of_negative:
  assumes "0 < n" "signed_last_nbits x n < 0"
  shows "signed_last_nbits x n = unsigned_last_nbits x n - pow2 n"
proof -
  have nonnegative: "0 \<le> unsigned_last_nbits x n"
    using unsigned_Lastnbits_range[OF assms(1)] by blast
  show ?thesis
  proof (cases "unsigned_last_nbits x n < pow2 (n-1)")
    case True
    have signed_value: "signed_last_nbits x n = unsigned_last_nbits x n"
      using True by (simp add: signed_last_nbits_def Let_def)
    with assms(2) nonnegative signed_value show ?thesis by linarith
  next
    case False
    then show ?thesis by (simp add: signed_last_nbits_def Let_def)
  qed
qed

lemma unsigned_signed_revolutive_greater_pos:
  assumes "0 < n" "0 < m" "m < n" "0 \<le> signed_last_nbits x m"
  shows "unsigned_last_nbits (signed_last_nbits x m) n =
    unsigned_last_nbits x m"
proof -
  have signed_unsigned:
      "signed_last_nbits x m = unsigned_last_nbits x m"
    by (rule signed_eq_unsigned_of_nonnegative[OF assms(2,4)])
  show ?thesis unfolding signed_unsigned
    by (rule unsigned_revolutive_greater[OF assms(1,2)])
      (use assms(3) in simp)
qed

lemma unsigned_signed_revolutive_greater_neg:
  assumes "0 < n" "0 < m" "m < n" "signed_last_nbits x m < 0"
  shows "unsigned_last_nbits (signed_last_nbits x m) n =
    pow2 n - pow2 m + unsigned_last_nbits x m"
proof -
  let ?s = "signed_last_nbits x m"
  have signed_form: "?s = unsigned_last_nbits x m - pow2 m"
    by (rule signed_eq_unsigned_minus_of_negative[OF assms(2,4)])
  have signed_range: "-pow2 (m-1) \<le> ?s"
    using signed_Lastnbits_range[OF assms(2)] by blast
  have width: "pow2 (m-1) \<le> pow2 n"
    by (rule pow2_mono; use assms in presburger)
  have lower: "-pow2 n \<le> ?s" using signed_range width by linarith
  have modulus_positive: "0 < pow2 n"
    by (rule pow2_positive) (use assms in simp)
  have modulo: "?s mod pow2 n = ?s + pow2 n"
    by (rule modulo_add_modulus_of_negative[OF modulus_positive assms(4) lower])
  show ?thesis
    apply (subst unsigned_last_nbits_def)
    apply (subst modulo)
    unfolding signed_form
    by (simp add: algebra_simps)
qed

lemma signed_unsigned_sub_l:
  assumes "0 < n"
  shows "signed_last_nbits (unsigned_last_nbits x n-y) n =
    signed_last_nbits (x-y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_sub[OF unsigned_last_nbits_eqmod[OF assms]
          Zbits.eqmod_refl]])

lemma signed_unsigned_sub_r:
  assumes "0 < n"
  shows "signed_last_nbits (x-unsigned_last_nbits y n) n =
    signed_last_nbits (x-y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_sub[OF Zbits.eqmod_refl
          unsigned_last_nbits_eqmod[OF assms]]])

lemma signed_unsigned_add_l:
  assumes "0 < n"
  shows "signed_last_nbits (unsigned_last_nbits x n+y) n =
    signed_last_nbits (x+y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_add[OF unsigned_last_nbits_eqmod[OF assms]
          Zbits.eqmod_refl]])

lemma signed_unsigned_add_r:
  assumes "0 < n"
  shows "signed_last_nbits (x+unsigned_last_nbits y n) n =
    signed_last_nbits (x+y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_add[OF Zbits.eqmod_refl
          unsigned_last_nbits_eqmod[OF assms]]])

lemma signed_unsigned_mul_l:
  assumes "0 < n"
  shows "signed_last_nbits (unsigned_last_nbits x n*y) n =
    signed_last_nbits (x*y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_mult[OF unsigned_last_nbits_eqmod[OF assms]
          Zbits.eqmod_refl]])

lemma signed_unsigned_mul_r:
  assumes "0 < n"
  shows "signed_last_nbits (x*unsigned_last_nbits y n) n =
    signed_last_nbits (x*y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_mult[OF Zbits.eqmod_refl
          unsigned_last_nbits_eqmod[OF assms]]])

lemma signed_signed_add_r:
  assumes "0 < n"
  shows "signed_last_nbits (x+signed_last_nbits y n) n =
    signed_last_nbits (x+y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_add[OF Zbits.eqmod_refl
          signed_last_nbits_eqmod[OF assms]]])

lemma signed_signed_add_l:
  assumes "0 < n"
  shows "signed_last_nbits (signed_last_nbits x n+y) n =
    signed_last_nbits (x+y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_add[OF signed_last_nbits_eqmod[OF assms]
          Zbits.eqmod_refl]])

lemma signed_signed_sub_r:
  assumes "0 < n"
  shows "signed_last_nbits (x-signed_last_nbits y n) n =
    signed_last_nbits (x-y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_sub[OF Zbits.eqmod_refl
          signed_last_nbits_eqmod[OF assms]]])

lemma signed_signed_sub_l:
  assumes "0 < n"
  shows "signed_last_nbits (signed_last_nbits x n-y) n =
    signed_last_nbits (x-y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_sub[OF signed_last_nbits_eqmod[OF assms]
          Zbits.eqmod_refl]])

lemma signed_signed_mul_l:
  assumes "0 < n"
  shows "signed_last_nbits (signed_last_nbits x n*y) n =
    signed_last_nbits (x*y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_mult[OF signed_last_nbits_eqmod[OF assms]
          Zbits.eqmod_refl]])

lemma signed_signed_mul_r:
  assumes "0 < n"
  shows "signed_last_nbits (x*signed_last_nbits y n) n =
    signed_last_nbits (x*y) n"
  by (rule signed_last_nbits_cong[OF assms
        Zbits.eqmod_mult[OF Zbits.eqmod_refl
          signed_last_nbits_eqmod[OF assms]]])

lemma unsigned_signed_add_l:
  assumes "0 < n"
  shows "unsigned_last_nbits (signed_last_nbits x n+y) n =
    unsigned_last_nbits (x+y) n"
  by (rule unsigned_last_nbits_cong[OF assms
        Zbits.eqmod_add[OF signed_last_nbits_eqmod[OF assms]
          Zbits.eqmod_refl]])

lemma unsigned_signed_add_r:
  assumes "0 < n"
  shows "unsigned_last_nbits (x+signed_last_nbits y n) n =
    unsigned_last_nbits (x+y) n"
  by (rule unsigned_last_nbits_cong[OF assms
        Zbits.eqmod_add[OF Zbits.eqmod_refl
          signed_last_nbits_eqmod[OF assms]]])

lemma unsigned_signed_sub_l:
  assumes "0 < n"
  shows "unsigned_last_nbits (signed_last_nbits x n-y) n =
    unsigned_last_nbits (x-y) n"
  by (rule unsigned_last_nbits_cong[OF assms
        Zbits.eqmod_sub[OF signed_last_nbits_eqmod[OF assms]
          Zbits.eqmod_refl]])

lemma unsigned_signed_sub_r:
  assumes "0 < n"
  shows "unsigned_last_nbits (x-signed_last_nbits y n) n =
    unsigned_last_nbits (x-y) n"
  by (rule unsigned_last_nbits_cong[OF assms
        Zbits.eqmod_sub[OF Zbits.eqmod_refl
          signed_last_nbits_eqmod[OF assms]]])

lemma unsigned_signed_mul_l:
  assumes "0 < n"
  shows "unsigned_last_nbits (signed_last_nbits x n*y) n =
    unsigned_last_nbits (x*y) n"
  by (rule unsigned_last_nbits_cong[OF assms
        Zbits.eqmod_mult[OF signed_last_nbits_eqmod[OF assms]
          Zbits.eqmod_refl]])

lemma unsigned_signed_mul_r:
  assumes "0 < n"
  shows "unsigned_last_nbits (x*signed_last_nbits y n) n =
    unsigned_last_nbits (x*y) n"
  by (rule unsigned_last_nbits_cong[OF assms
        Zbits.eqmod_mult[OF Zbits.eqmod_refl
          signed_last_nbits_eqmod[OF assms]]])

context
begin

private lemma qcp_unsigned_eq_source:
  "0 \<le> x \<and> x < pow2 n \<Longrightarrow> unsigned_last_nbits x n = x"
  by (auto intro: unsigned_last_nbits_eq)
private lemma qcp_signed_eq_source:
  "0 < n \<Longrightarrow> - pow2 (n-1) \<le> x \<and> x < pow2 (n-1) \<Longrightarrow>
   signed_last_nbits x n = x"
  by (auto intro: signed_last_nbits_eq)
private lemma qcp_unsigned_cong:
  "x = y \<Longrightarrow> unsigned_last_nbits x n = unsigned_last_nbits y n" by simp
private lemma qcp_signed_cong:
  "x = y \<Longrightarrow> signed_last_nbits x n = signed_last_nbits y n" by simp

ML_file "Support/IntLib_Rewrite.ML"

method_setup qcp_int_simpl = \<open>Scan.lift Args.name >> (fn family => fn ctxt =>
  let
    val uu = (@{thms unsigned_unsigned_add_l unsigned_unsigned_add_r
      unsigned_unsigned_sub_l unsigned_unsigned_sub_r unsigned_unsigned_mul_l unsigned_unsigned_mul_r
      unsigned_revolutive unsigned_unsigned_mul_l_add_other unsigned_unsigned_mul_r_add_other
      unsigned_unsigned_mul_l_sub_other unsigned_unsigned_mul_r_sub_other
      unsigned_unsigned_add_l_sub_other unsigned_unsigned_add_r_sub_other
      unsigned_unsigned_mul_l_mul_other unsigned_unsigned_mul_r_mul_other
      unsigned_unsigned_add_l_add_other unsigned_unsigned_add_r_add_other
      unsigned_unsigned_add_mul_l_other unsigned_unsigned_add_mul_r_other
      unsigned_unsigned_sub_mul_l_other unsigned_unsigned_sub_mul_r_other}, SOME @{thm qcp_unsigned_cong});
    val ss = (@{thms signed_signed_add_l signed_signed_add_r signed_signed_sub_l signed_signed_sub_r
      signed_signed_mul_l signed_signed_mul_r signed_revolutive}, SOME @{thm qcp_signed_cong});
    val us = (@{thms unsigned_signed_add_l unsigned_signed_add_r unsigned_signed_sub_l unsigned_signed_sub_r
      unsigned_signed_mul_l unsigned_signed_mul_r unsigned_signed_revolutive}, NONE);
    val su = (@{thms signed_unsigned_add_l signed_unsigned_add_r signed_unsigned_sub_l signed_unsigned_sub_r
      signed_unsigned_mul_l signed_unsigned_mul_r signed_unsigned_revolutive}, NONE);
    fun run (rs, fallback) = QCP_IntLib_Rewrite.rules_repeat rs fallback ctxt;
    val tactic = (case family of
        "uu" => run uu | "ss" => run ss | "us" => run us | "su" => run su
      | "all" => QCP_IntLib_Rewrite.simplify (uu,ss,us,su) ctxt
      | "eq" => QCP_IntLib_Rewrite.last_repeat @{thm qcp_unsigned_eq_source} @{thm qcp_signed_eq_source} ctxt
      | _ => error "Unknown internal IntLib method family");
  in SIMPLE_METHOD' tactic end)\<close>

method_setup qcp_lastnbits_eq_step = \<open>Args.term >> (fn t => fn ctxt =>
  SIMPLE_METHOD' (QCP_IntLib_Rewrite.last_step @{thm qcp_unsigned_eq_source}
    @{thm qcp_signed_eq_source} ctxt t))\<close>

method unsigned_unsigned_simpl = (qcp_int_simpl uu)
method signed_signed_simpl = (qcp_int_simpl ss)
method unsigned_signed_simpl = (qcp_int_simpl us)
method signed_unsigned_simpl = (qcp_int_simpl su)
method lastnbits_simpl = (qcp_int_simpl all)
method lastnbits_eq_step for t :: int = (qcp_lastnbits_eq_step t)
method lastnbits_eq = (qcp_int_simpl eq)

end

lemma Ztestbits_unsigned_eq:
  assumes "m < n"
  shows "Ztestbit (unsigned_last_nbits x n) m = Ztestbit x m"
proof (cases "m < 0")
  case True
  then show ?thesis by (simp add: Ztestbit_def)
next
  case False
  with assms have n_nonnegative: "0 \<le> n" by linarith
  show ?thesis using assms False
    by (simp add: unsigned_last_nbits_take_bit[OF n_nonnegative]
        Ztestbit_def bit_take_bit_iff)
qed

lemma Ztestbits_unsigned_high:
  assumes "0 \<le> n" "n \<le> m"
  shows "Ztestbit (unsigned_last_nbits x n) m = False"
  using assms
  by (simp add: unsigned_last_nbits_take_bit Ztestbit_def bit_take_bit_iff)

lemma Ztestbits_signed_eq:
  assumes "0 \<le> m" "m < n"
  shows "Ztestbit (signed_last_nbits x n) m = Ztestbit x m"
proof -
  have n_positive: "0 < n" using assms by linarith
  have n_nonnegative: "0 \<le> n" using n_positive by simp
  have related:
      "Zbits.eqmod (two_power_nat (nat n)) (signed_last_nbits x n) x"
    using signed_last_nbits_eqmod[OF n_positive]
      pow2_two_power_nat[OF n_nonnegative]
    by simp
  have upper: "m < int (nat n)" using assms n_nonnegative by simp
  show ?thesis
    by (rule Zbits.same_bits_eqmod[OF related assms(1) upper])
qed

lemma Ztestbits_signed_high_lt:
  assumes "0 \<le> n" "n \<le> m"
    and below: "unsigned_last_nbits x n < pow2 (n-1)"
  shows "Ztestbit (signed_last_nbits x n) m = False"
proof (cases "n=0")
  case True
  with below show ?thesis
    by (simp add: unsigned_last_nbits_def pow2_def zpow_def)
next
  case False
  with assms(1) have positive: "0 < n" by simp
  have signed_unsigned:
      "signed_last_nbits x n = unsigned_last_nbits x n"
    using below by (simp add: signed_last_nbits_def Let_def)
  show ?thesis unfolding signed_unsigned
    by (rule Ztestbits_unsigned_high[OF assms(1,2)])
qed

lemma Ztestbits_signed_high_ge:
  assumes "0 \<le> n" "n \<le> m"
    and above: "pow2 (n-1) \<le> unsigned_last_nbits x n"
  shows "Ztestbit (signed_last_nbits x n) m = True"
proof (cases "n=0")
  case True
  have m_nonnegative: "0 \<le> m" using assms True by simp
  show ?thesis using True m_nonnegative
    by (simp add: signed_last_nbits_def unsigned_last_nbits_def
        pow2_def zpow_def Ztestbit_def)
next
  case False
  with assms(1) have positive: "0 < n" by simp
  let ?s = "signed_last_nbits x n"
  have signed_form: "?s = unsigned_last_nbits x n - pow2 n"
    unfolding signed_last_nbits_def Let_def using above by simp
  have unsigned_range:
      "0 \<le> unsigned_last_nbits x n \<and>
       unsigned_last_nbits x n < pow2 n"
    by (rule unsigned_Lastnbits_range[OF positive])
  have signed_negative: "?s < 0" unfolding signed_form
    using unsigned_range by linarith
  have signed_lower: "-pow2 n \<le> ?s" unfolding signed_form
    using unsigned_range by linarith
  have modulus: "two_power_nat (nat n) = pow2 n"
    using pow2_two_power_nat[OF assms(1)] by simp
  have index: "int (nat n) \<le> m" using assms by simp
  have signed_lower': "-two_power_nat (nat n) \<le> ?s"
    using signed_lower modulus by simp
  have "Ztestbit ?s m"
    by (rule Zbits.Ztestbit_above_neg
          [OF signed_lower' signed_negative index])
  then show ?thesis by simp
qed

lemma Ztestbits_signed_high:
  assumes "0 \<le> n" "n \<le> m"
  shows "Ztestbit (signed_last_nbits x n) m =
    (pow2 (n-1) \<le> unsigned_last_nbits x n)"
proof (cases "pow2 (n-1) \<le> unsigned_last_nbits x n")
  case True
  then show ?thesis
    using Ztestbits_signed_high_ge[OF assms True] by simp
next
  case False
  then have below: "unsigned_last_nbits x n < pow2 (n-1)" by simp
  show ?thesis using Ztestbits_signed_high_lt[OF assms below] False by simp
qed

theorem unsigned_last_nbits_land_distr:
  fixes x y :: int
  assumes "0 \<le> n"
  shows "unsigned_last_nbits (x AND y) n =
    (unsigned_last_nbits x n AND unsigned_last_nbits y n)"
  using assms by (simp add: unsigned_last_nbits_take_bit)

theorem unsigned_last_nbits_lor_distr:
  fixes x y :: int
  assumes "0 \<le> n"
  shows "unsigned_last_nbits (x OR y) n =
    (unsigned_last_nbits x n OR unsigned_last_nbits y n)"
  using assms by (simp add: unsigned_last_nbits_take_bit)

theorem unsigned_last_nbits_ldiff_distr:
  fixes x y :: int
  assumes "0 \<le> n"
  shows "unsigned_last_nbits (x AND NOT y) n =
    (unsigned_last_nbits x n AND NOT (unsigned_last_nbits y n))"
proof (rule bit_eqI)
  fix k
  show "bit (unsigned_last_nbits (x AND NOT y) n) k =
    bit (unsigned_last_nbits x n AND NOT (unsigned_last_nbits y n)) k"
    using assms
    by (auto simp: unsigned_last_nbits_take_bit bit_simps)
qed

theorem unsigned_last_nbits_lxor_distr:
  fixes x y :: int
  assumes "0 \<le> n"
  shows "unsigned_last_nbits (x XOR y) n =
    (unsigned_last_nbits x n XOR unsigned_last_nbits y n)"
  using assms by (simp add: unsigned_last_nbits_take_bit)

theorem unsigned_last_nbits_land_missing_l:
  fixes x y :: int
  assumes "0 \<le> n" "0 \<le> x" "x < pow2 n"
  shows "unsigned_last_nbits (x AND y) n = (x AND y)"
proof -
  have truncated: "unsigned_last_nbits x n = x"
    by (rule unsigned_last_nbits_eq[OF assms(2,3)])
  have x_take: "take_bit (nat n) x = x"
    using unsigned_last_nbits_take_bit[OF assms(1), of x] truncated by simp
  show ?thesis
  proof (rule bit_eqI)
    fix k
    have below: "bit x k \<Longrightarrow> k < nat n"
    proof -
      assume bit_x: "bit x k"
      have "bit (take_bit (nat n) x) k" using x_take bit_x by simp
      then show "k < nat n" by (simp add: bit_take_bit_iff)
    qed
    show "bit (unsigned_last_nbits (x AND y) n) k = bit (x AND y) k"
      using x_take assms(1) below
      by (auto simp: unsigned_last_nbits_take_bit bit_simps bit_take_bit_iff)
  qed
qed

theorem unsigned_last_nbits_land_missing_r:
  fixes x y :: int
  assumes "0 \<le> n" "0 \<le> y" "y < pow2 n"
  shows "unsigned_last_nbits (x AND y) n = (x AND y)"
  using unsigned_last_nbits_land_missing_l
    [where n=n and x=y and y=x, OF assms]
  by (simp add: and.commute)

theorem unsigned_last_nbits_land_clear_l:
  fixes x y :: int
  assumes "0 \<le> n"
  shows "(unsigned_last_nbits x n AND unsigned_last_nbits y n) =
    (x AND unsigned_last_nbits y n)"
proof (rule bit_eqI)
  fix k
  show "bit (unsigned_last_nbits x n AND unsigned_last_nbits y n) k =
    bit (x AND unsigned_last_nbits y n) k"
    using assms
    by (auto simp: unsigned_last_nbits_take_bit bit_simps)
qed

theorem unsigned_last_nbits_land_clear_r:
  fixes x y :: int
  assumes "0 \<le> n"
  shows "(unsigned_last_nbits x n AND unsigned_last_nbits y n) =
    (unsigned_last_nbits x n AND y)"
proof (rule bit_eqI)
  fix k
  show "bit (unsigned_last_nbits x n AND unsigned_last_nbits y n) k =
    bit (unsigned_last_nbits x n AND y) k"
    using assms
    by (auto simp: unsigned_last_nbits_take_bit bit_simps)
qed

theorem unsigned_last_nbits_lor_distr_missing:
  fixes x y :: int
  assumes "0 \<le> n" "0 \<le> x" "x < pow2 n" "0 \<le> y" "y < pow2 n"
  shows "unsigned_last_nbits (x OR y) n = (x OR y)"
  using unsigned_last_nbits_lor_distr[OF assms(1), of x y]
    unsigned_last_nbits_eq[OF assms(2,3)]
    unsigned_last_nbits_eq[OF assms(4,5)]
  by simp

theorem unsigned_last_nbits_ldiff_distr_missing_l:
  fixes x y :: int
  assumes "0 \<le> n" "0 \<le> x" "x < pow2 n"
  shows "unsigned_last_nbits (x AND NOT y) n = (x AND NOT y)"
proof -
  have truncated: "unsigned_last_nbits x n = x"
    by (rule unsigned_last_nbits_eq[OF assms(2,3)])
  have x_take: "x = take_bit (nat n) x"
    using truncated unsigned_last_nbits_take_bit[OF assms(1), of x]
    by simp
  have clear_not:
      "x AND NOT (unsigned_last_nbits y n) = x AND NOT y"
  proof (rule bit_eqI)
    fix k
    have below: "bit x k \<Longrightarrow> k < nat n"
    proof -
      assume bit_x: "bit x k"
      have "bit (take_bit (nat n) x) k" using x_take bit_x by simp
      then show "k < nat n" by (simp add: bit_take_bit_iff)
    qed
    show "bit (x AND NOT (unsigned_last_nbits y n)) k =
      bit (x AND NOT y) k"
      using assms x_take below
      by (auto simp: unsigned_last_nbits_take_bit bit_simps)
  qed
  show ?thesis
    using unsigned_last_nbits_ldiff_distr[OF assms(1), of x y]
      truncated clear_not by simp
qed

theorem unsigned_last_nbits_lxor_distr_missing:
  fixes x y :: int
  assumes "0 \<le> n" "0 \<le> x" "x < pow2 n" "0 \<le> y" "y < pow2 n"
  shows "unsigned_last_nbits (x XOR y) n = (x XOR y)"
  using unsigned_last_nbits_lxor_distr[OF assms(1), of x y]
    unsigned_last_nbits_eq[OF assms(2,3)]
    unsigned_last_nbits_eq[OF assms(4,5)]
  by simp

unbundle no bit_operations_syntax

end
