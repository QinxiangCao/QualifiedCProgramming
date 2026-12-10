theory IEEE754Compat_Core
  imports
    Main
    IEEE_Floating_Point.Conversion_IEEE_Float
    Unifysl.RocqDatatypes
begin

section \<open>QCP adapter for the AFP IEEE-754 model\<close>

text \<open>
  This theory contains Isabelle-specific representation support.  It is not a
  mirror of a Rocq source file.  In particular, the public names from
  \<open>SeparationLogic/FloatLib.v\<close> remain in \<open>FloatLib.thy\<close>.

  AFP's generic nearest-even equation is deliberately not used here: its
  source carries a FIXME about the tie preference.  Instead, the adapter first
  computes Rocq's deterministic Flocq-style integer rounding result and then
  encodes that exact dyadic value with AFP's finite-float conversion.  The
  accompanying format-bound proof covers binary32, binary64 and binary128, so
  nearest-even no longer depends on a closest-candidate choice.
\<close>

datatype (plugins del: "quickcheck") mode = mode_NE | mode_ZR | mode_DN | mode_UP | mode_NA

type_synonym qcp_ieee32 = "(8, 23) IEEE.float"
type_synonym qcp_ieee64 = "(11, 52) IEEE.float"
type_synonym qcp_ieee128 = "(15, 112) IEEE.float"

definition qcp_word_length :: "('e::len, 'f::len) IEEE.float itself \<Rightarrow> nat" where
  "qcp_word_length _ = Suc (LENGTH('e) + LENGTH('f))"

definition qcp_modulus :: "nat \<Rightarrow> int" where
  "qcp_modulus n = 2 ^ n"

definition qcp_normalized_bits :: "nat \<Rightarrow> int \<Rightarrow> int" where
  "qcp_normalized_bits n z = z mod qcp_modulus n"

definition qcp_bits_of_float :: "('e::len, 'f::len) IEEE.float \<Rightarrow> int" where
  "qcp_bits_of_float x =
     int (IEEE.sign x) * 2 ^ (LENGTH('e) + LENGTH('f)) +
     int (IEEE.exponent x) * 2 ^ LENGTH('f) + int (IEEE.fraction x)"

definition qcp_float_of_bits :: "int \<Rightarrow> ('e::len, 'f::len) IEEE.float" where
  "qcp_float_of_bits z = IEEE.Abs_float
     ((of_int (z div 2 ^ (LENGTH('e) + LENGTH('f))) :: 1 word),
      (of_int (z div 2 ^ LENGTH('f)) :: 'e word),
      (of_int z :: 'f word))"

lemma qcp_bits_of_float_bounds:
  "0 \<le> qcp_bits_of_float (x :: ('e::len, 'f::len) IEEE.float) \<and>
   qcp_bits_of_float x < 2 ^ qcp_word_length TYPE(('e, 'f) IEEE.float)"
  unfolding qcp_bits_of_float_def qcp_word_length_def
  apply transfer
  apply (auto simp: power_add)
  subgoal for s e f
  proof -
    have s_bound: "uint s \<le> 1"
      using uint_lt2p[of s] by simp
    have e_bound: "uint e \<le> (2::int) ^ LENGTH('e) - 1"
      using uint_lt2p[of e] by linarith
    have f_bound: "uint f \<le> (2::int) ^ LENGTH('f) - 1"
      using uint_lt2p[of f] by linarith
    have e_pos: "0 < (2::int) ^ LENGTH('e)" by simp
    have f_pos: "0 < (2::int) ^ LENGTH('f)" by simp
    have sign_part:
      "uint s * ((2::int) ^ LENGTH('e) * 2 ^ LENGTH('f)) \<le>
       1 * (2 ^ LENGTH('e) * 2 ^ LENGTH('f))"
      using s_bound by (intro mult_right_mono; simp)
    have exponent_part:
      "uint e * (2::int) ^ LENGTH('f) \<le>
       (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f)"
      using e_bound f_pos by (intro mult_right_mono; simp)
    have total_le:
      "uint s * (2 ^ LENGTH('e) * 2 ^ LENGTH('f)) +
         uint e * 2 ^ LENGTH('f) + uint f \<le>
       1 * (2 ^ LENGTH('e) * 2 ^ LENGTH('f)) +
         (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f) +
         (2 ^ LENGTH('f) - 1)"
      using sign_part exponent_part f_bound by linarith
    have upper_eq:
      "(1::int) * (2 ^ LENGTH('e) * 2 ^ LENGTH('f)) +
         (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f) +
         (2 ^ LENGTH('f) - 1) =
       2 * (2 ^ LENGTH('e) * 2 ^ LENGTH('f)) - 1"
      by (simp add: algebra_simps)
    show ?thesis
      using total_le upper_eq e_pos f_pos by linarith
  qed
  done

text \<open>
  The following equations are the executable field-level receipt for bit
  decoding.  Word conversion supplies the required modulo operation, so the
  equations also apply to negative and oversized source integers.
\<close>

lemma qcp_float_of_bits_sign [simp]:
  "IEEE.sign (qcp_float_of_bits z :: ('e::len, 'f::len) IEEE.float) =
     unat (of_int (z div 2 ^ (LENGTH('e) + LENGTH('f))) :: 1 word)"
  by (simp add: qcp_float_of_bits_def IEEE.sign_def IEEE.Abs_float_inverse)

lemma qcp_float_of_bits_exponent [simp]:
  "IEEE.exponent (qcp_float_of_bits z :: ('e::len, 'f::len) IEEE.float) =
     unat (of_int (z div 2 ^ LENGTH('f)) :: 'e word)"
  by (simp add: qcp_float_of_bits_def IEEE.exponent_def IEEE.Abs_float_inverse)

lemma qcp_float_of_bits_fraction [simp]:
  "IEEE.fraction (qcp_float_of_bits z :: ('e::len, 'f::len) IEEE.float) =
     unat (of_int z :: 'f word)"
  by (simp add: qcp_float_of_bits_def IEEE.fraction_def IEEE.Abs_float_inverse)

lemma qcp_bits_of_float_of_bits [simp]:
  "qcp_bits_of_float (qcp_float_of_bits z :: ('e::len, 'f::len) IEEE.float) =
     qcp_normalized_bits (qcp_word_length TYPE(('e, 'f) IEEE.float)) z"
proof -
  let ?F = "2 ^ LENGTH('f) :: int"
  let ?E = "2 ^ LENGTH('e) :: int"
  have inner:
    "z mod (?F * ?E) = ?F * (z div ?F mod ?E) + z mod ?F"
    by (rule zmod_zmult2_eq; simp)
  have outer:
    "z mod ((?F * ?E) * 2) =
       (?F * ?E) * (z div (?F * ?E) mod 2) + z mod (?F * ?E)"
    by (rule zmod_zmult2_eq; simp)
  show ?thesis
    unfolding qcp_bits_of_float_def qcp_normalized_bits_def qcp_modulus_def
      qcp_word_length_def
    using inner outer
    by (simp add: uint_word_of_int_eq power_add take_bit_eq_mod algebra_simps)
qed

section \<open>Classification, comparison and canonical NaNs\<close>

definition qcp_canonical_nan :: "('e::len, 'f::len) IEEE.float" where
  "qcp_canonical_nan = IEEE.Abs_float
     ((0 :: 1 word), (-1 :: 'e word), (1 :: 'f word))"

definition qcp_normalize_nan ::
    "('e::len, 'f::len) IEEE.float \<Rightarrow> ('e, 'f) IEEE.float" where
  "qcp_normalize_nan x = (if IEEE.is_nan x then qcp_canonical_nan else x)"

lemma qcp_canonical_nan_fields [simp]:
  "IEEE.sign (qcp_canonical_nan :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.exponent (qcp_canonical_nan :: ('e::len, 'f::len) IEEE.float) =
     2 ^ LENGTH('e) - 1"
  "IEEE.fraction (qcp_canonical_nan :: ('e::len, 'f::len) IEEE.float) = 1"
  by (simp_all add: qcp_canonical_nan_def IEEE.sign_def IEEE.exponent_def
      IEEE.fraction_def IEEE.Abs_float_inverse word_size unat_minus_one_word)

lemma qcp_canonical_nan_is_nan [simp]:
  "IEEE.is_nan (qcp_canonical_nan :: ('e::len, 'f::len) IEEE.float)"
  by (simp add: IEEE.is_nan_def IEEE.emax_def unat_minus_one_word)

lemma qcp_zero_fields [simp]:
  "IEEE.sign (0 :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.sign (- 0 :: ('e::len, 'f::len) IEEE.float) = 1"
  "IEEE.exponent (0 :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.exponent (- 0 :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.fraction (0 :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.fraction (- 0 :: ('e::len, 'f::len) IEEE.float) = 0"
  subgoal by transfer auto
  subgoal by transfer auto
  subgoal by transfer auto
  subgoal by transfer auto
  subgoal by transfer auto
  subgoal by transfer auto
  done

lemma qcp_infinity_fields [simp]:
  "IEEE.sign (IEEE.plus_infinity :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.sign (IEEE.minus_infinity :: ('e::len, 'f::len) IEEE.float) = 1"
  "IEEE.exponent (IEEE.plus_infinity :: ('e::len, 'f::len) IEEE.float) =
     IEEE.emax TYPE(('e, 'f) IEEE.float)"
  "IEEE.exponent (IEEE.minus_infinity :: ('e::len, 'f::len) IEEE.float) =
     IEEE.emax TYPE(('e, 'f) IEEE.float)"
  "IEEE.fraction (IEEE.plus_infinity :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.fraction (IEEE.minus_infinity :: ('e::len, 'f::len) IEEE.float) = 0"
  subgoal by transfer auto
  subgoal by transfer auto
  subgoal by transfer (simp add: IEEE.emax_def unat_minus_one_word)
  subgoal by transfer (simp add: IEEE.emax_def unat_minus_one_word)
  subgoal by transfer auto
  subgoal by transfer auto
  done

lemma qcp_extreme_finite_fields [simp]:
  "IEEE.sign (IEEE.topfloat :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.sign (IEEE.bottomfloat :: ('e::len, 'f::len) IEEE.float) = 1"
  "IEEE.exponent (IEEE.topfloat :: ('e::len, 'f::len) IEEE.float) =
     2 ^ LENGTH('e) - 2"
  "IEEE.exponent (IEEE.bottomfloat :: ('e::len, 'f::len) IEEE.float) =
     2 ^ LENGTH('e) - 2"
  "IEEE.fraction (IEEE.topfloat :: ('e::len, 'f::len) IEEE.float) =
     2 ^ LENGTH('f) - 1"
  "IEEE.fraction (IEEE.bottomfloat :: ('e::len, 'f::len) IEEE.float) =
     2 ^ LENGTH('f) - 1"
  by (simp_all add: topfloat_simps bottomfloat_simps emax_eq)

lemma qcp_bits_of_extreme_values [simp]:
  "qcp_bits_of_float (IEEE.plus_infinity :: ('e::len, 'f::len) IEEE.float) =
     (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f)"
  "qcp_bits_of_float (IEEE.minus_infinity :: ('e::len, 'f::len) IEEE.float) =
     2 ^ (LENGTH('e) + LENGTH('f)) +
       (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f)"
  "qcp_bits_of_float (IEEE.topfloat :: ('e::len, 'f::len) IEEE.float) =
     (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f) - 1"
  "qcp_bits_of_float (IEEE.bottomfloat :: ('e::len, 'f::len) IEEE.float) =
     2 ^ (LENGTH('e) + LENGTH('f)) +
       (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f) - 1"
proof -
  have exponent_two: "2 \<le> (2::nat) ^ LENGTH('e)"
    by (cases "LENGTH('e)"; simp)
  show
    "qcp_bits_of_float (IEEE.plus_infinity :: ('e, 'f) IEEE.float) =
       (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f)"
    by (simp add: qcp_bits_of_float_def emax_eq algebra_simps)
  show
    "qcp_bits_of_float (IEEE.minus_infinity :: ('e, 'f) IEEE.float) =
       2 ^ (LENGTH('e) + LENGTH('f)) +
         (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f)"
    by (simp add: qcp_bits_of_float_def emax_eq algebra_simps)
  show
    "qcp_bits_of_float (IEEE.topfloat :: ('e, 'f) IEEE.float) =
       (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f) - 1"
    using exponent_two
    by (simp add: qcp_bits_of_float_def algebra_simps of_nat_diff)
  show
    "qcp_bits_of_float (IEEE.bottomfloat :: ('e, 'f) IEEE.float) =
       2 ^ (LENGTH('e) + LENGTH('f)) +
         (2 ^ LENGTH('e) - 1) * 2 ^ LENGTH('f) - 1"
    using exponent_two
    by (simp add: qcp_bits_of_float_def algebra_simps of_nat_diff)
qed

definition qcp_min_positive_subnormal ::
    "('e::len, 'f::len) IEEE.float" where
  "qcp_min_positive_subnormal = qcp_float_of_bits 1"

lemma qcp_min_positive_subnormal_fields [simp]:
  "IEEE.sign (qcp_min_positive_subnormal :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.exponent (qcp_min_positive_subnormal :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.fraction (qcp_min_positive_subnormal :: ('e::len, 'f::len) IEEE.float) = 1"
  by (simp_all add: qcp_min_positive_subnormal_def)

lemma qcp_min_positive_subnormal_classification [simp]:
  "IEEE.is_denormal
     (qcp_min_positive_subnormal :: ('e::len, 'f::len) IEEE.float)"
  "IEEE.is_finite
     (qcp_min_positive_subnormal :: ('e::len, 'f::len) IEEE.float)"
  "\<not> IEEE.is_zero
     (qcp_min_positive_subnormal :: ('e::len, 'f::len) IEEE.float)"
  by (simp_all add: IEEE.is_denormal_def IEEE.is_finite_def IEEE.is_zero_def)

lemma qcp_min_positive_subnormal_bits [simp]:
  "qcp_bits_of_float
     (qcp_min_positive_subnormal :: ('e::len, 'f::len) IEEE.float) = 1"
  by (simp add: qcp_min_positive_subnormal_def qcp_normalized_bits_def
      qcp_modulus_def qcp_word_length_def)

lemma qcp_min_positive_subnormal_value:
  "IEEE.valof (qcp_min_positive_subnormal :: ('e::len, 'f::len) IEEE.float) =
     (2 / 2 ^ IEEE.bias TYPE(('e, 'f) IEEE.float)) *
       (1 / 2 ^ LENGTH('f))"
  by (simp add: valof_eq)

lemma qcp_valof_zeros [simp]:
  "IEEE.valof (0 :: ('e::len, 'f::len) IEEE.float) = 0"
  "IEEE.valof (- 0 :: ('e::len, 'f::len) IEEE.float) = 0"
  subgoal by transfer auto
  subgoal by transfer auto
  done

lemma qcp_normalize_nan_is_nan [simp]:
  "IEEE.is_nan (qcp_normalize_nan x) = IEEE.is_nan x"
  by (simp add: qcp_normalize_nan_def)

definition qcp_compare ::
    "('e::len, 'f::len) IEEE.float \<Rightarrow> ('e, 'f) IEEE.float \<Rightarrow>
      RocqDatatypes.comparison option" where
  "qcp_compare x y =
     (case IEEE.fcompare x y of IEEE.Lt \<Rightarrow> Some RocqDatatypes.Lt
      | IEEE.Eq \<Rightarrow> Some RocqDatatypes.Eq
      | IEEE.Gt \<Rightarrow> Some RocqDatatypes.Gt | IEEE.Und \<Rightarrow> None)"

lemma qcp_compare_nan_left [simp]: "IEEE.is_nan x \<Longrightarrow> qcp_compare x y = None"
  by (simp add: qcp_compare_def IEEE.fcompare_def)

lemma qcp_compare_nan_right [simp]: "IEEE.is_nan y \<Longrightarrow> qcp_compare x y = None"
  by (simp add: qcp_compare_def IEEE.fcompare_def)

lemma qcp_compare_zeros [simp]:
  "qcp_compare (0 :: ('e::len, 'f::len) IEEE.float) (- 0) = Some RocqDatatypes.Eq"
  by (simp add: qcp_compare_def IEEE.fcompare_def IEEE.is_nan_def
      IEEE.is_infinity_def IEEE.emax_def)

definition qcp_valof_opt :: "('e::len, 'f::len) IEEE.float \<Rightarrow> real option" where
  "qcp_valof_opt x = (if IEEE.is_finite x then Some (IEEE.valof x) else None)"

definition qcp_valof_total :: "('e::len, 'f::len) IEEE.float \<Rightarrow> real" where
  "qcp_valof_total x = (case qcp_valof_opt x of Some r \<Rightarrow> r | None \<Rightarrow> 0)"

lemma qcp_valof_opt_finite [simp]:
  "IEEE.is_finite x \<Longrightarrow> qcp_valof_opt x = Some (IEEE.valof x)"
  by (simp add: qcp_valof_opt_def)

section \<open>Unbounded Flocq-style binary rounding definitions\<close>

definition qcp_scale2 :: "int \<Rightarrow> real" where
  "qcp_scale2 e = (if 0 \<le> e then 2 ^ nat e else inverse (2 ^ nat (- e)))"

definition qcp_FLT_exp :: "int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> int" where
  "qcp_FLT_exp emin precision e = max (e - int precision) emin"

definition qcp_binary_exponent :: "real \<Rightarrow> int" where
  "qcp_binary_exponent x =
     (if x = 0 then 0 else floor (log 2 (abs x)) + 1)"

definition qcp_cexp :: "int \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> int" where
  "qcp_cexp emin precision x = qcp_FLT_exp emin precision (qcp_binary_exponent x)"

definition qcp_round_int :: "mode \<Rightarrow> real \<Rightarrow> int" where
  "qcp_round_int m x =
     (let lo = floor x; hi = ceiling x
      in case m of
        mode_ZR \<Rightarrow> (if 0 \<le> x then lo else hi)
      | mode_DN \<Rightarrow> lo
      | mode_UP \<Rightarrow> hi
      | mode_NA \<Rightarrow>
          (if x - of_int lo < of_int hi - x then lo
           else if of_int hi - x < x - of_int lo then hi
           else if x < 0 then lo else hi)
      | mode_NE \<Rightarrow>
          (if x - of_int lo < of_int hi - x then lo
           else if of_int hi - x < x - of_int lo then hi
           else if even lo then lo else hi))"

definition qcp_flt_round :: "int \<Rightarrow> nat \<Rightarrow> mode \<Rightarrow> real \<Rightarrow> real" where
  "qcp_flt_round emin precision m x =
     (let e = qcp_cexp emin precision x
      in of_int (qcp_round_int m (x / qcp_scale2 e)) * qcp_scale2 e)"

definition qcp_generic_format :: "int \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> bool" where
  "qcp_generic_format emin precision x \<longleftrightarrow>
     (\<exists>mantissa. x = of_int mantissa * qcp_scale2 (qcp_cexp emin precision x))"

section \<open>Deterministic finite-format rounding\<close>

lemma qcp_threshold_positive [simp]:
  "0 < IEEE.threshold TYPE(('e::len, 'f::len) IEEE.float)"
proof -
  have fraction_le_one:
    "(1::real) / 2 ^ Suc (LENGTH('f)) \<le> 1"
  proof -
    have "(1::real) \<le> 2 ^ LENGTH('f)"
      by (rule one_le_power; simp)
    then show ?thesis
      by (simp add: divide_le_eq_1 power_Suc; linarith)
  qed
  have leading_positive:
    "0 < (2::real) ^ (IEEE.emax TYPE(('e, 'f) IEEE.float) - 1) /
      2 ^ IEEE.bias TYPE(('e, 'f) IEEE.float)"
    by simp
  show ?thesis
    unfolding IEEE.threshold_def
    using fraction_le_one leading_positive by (intro mult_pos_pos; linarith)
qed

lemma qcp_largest_positive [simp]:
  "0 < IEEE.largest TYPE(('e::len, 'f::len) IEEE.float)"
proof -
  have fraction_le_one:
    "(1::real) / 2 ^ LENGTH('f) \<le> 1"
  proof -
    have "(1::real) \<le> 2 ^ LENGTH('f)"
      by (rule one_le_power; simp)
    then show ?thesis
      by (simp add: divide_le_eq_1)
  qed
  have leading_positive:
    "0 < (2::real) ^ (IEEE.emax TYPE(('e, 'f) IEEE.float) - 1) /
      2 ^ IEEE.bias TYPE(('e, 'f) IEEE.float)"
    by simp
  show ?thesis
    unfolding IEEE.largest_def
    using fraction_le_one leading_positive by (intro mult_pos_pos; linarith)
qed

definition qcp_ieee_precision ::
    "('e::len, 'f::len) IEEE.float itself \<Rightarrow> nat" where
  "qcp_ieee_precision _ = Suc LENGTH('f)"

definition qcp_ieee_emin ::
    "('e::len, 'f::len) IEEE.float itself \<Rightarrow> int" where
  "qcp_ieee_emin x =
     1 - int (IEEE.bias x) - int (IEEE.fracwidth x)"

definition qcp_flt_round_float ::
    "int \<Rightarrow> nat \<Rightarrow> mode \<Rightarrow> real \<Rightarrow> Float.float" where
  "qcp_flt_round_float emin precision mode x =
     (let e = qcp_cexp emin precision x
      in Float (qcp_round_int mode (x / qcp_scale2 e)) e)"

definition qcp_round_nearest_even :: "real \<Rightarrow> ('e::len, 'f::len) IEEE.float" where
  "qcp_round_nearest_even y =
     (if y \<le> - IEEE.threshold TYPE(('e, 'f) IEEE.float) then IEEE.minus_infinity
      else if y \<ge> IEEE.threshold TYPE(('e, 'f) IEEE.float) then IEEE.plus_infinity
      else Conversion_IEEE_Float.of_finite_Float
        (qcp_flt_round_float
          (qcp_ieee_emin TYPE(('e, 'f) IEEE.float))
          (qcp_ieee_precision TYPE(('e, 'f) IEEE.float))
          mode_NE y))"

definition qcp_round_raw ::
    "mode \<Rightarrow> real \<Rightarrow> ('e::len, 'f::len) IEEE.float" where
  "qcp_round_raw m y =
     (case m of
        mode_NE \<Rightarrow> qcp_round_nearest_even y
      | mode_NA \<Rightarrow> IEEE.round IEEE.roundNearestTiesToAway y
      | mode_ZR \<Rightarrow> IEEE.round IEEE.roundTowardZero y
      | mode_DN \<Rightarrow> IEEE.round IEEE.roundTowardNegative y
      | mode_UP \<Rightarrow> IEEE.round IEEE.roundTowardPositive y)"

definition qcp_round ::
    "mode \<Rightarrow> bool \<Rightarrow> real \<Rightarrow> ('e::len, 'f::len) IEEE.float" where
  "qcp_round m negative_zero y =
     (let x = qcp_round_raw m y
      in if IEEE.is_zero x then if negative_zero then - 0 else 0 else x)"

lemma qcp_round_nearest_even_overflow_neg [simp]:
  "y \<le> - IEEE.threshold TYPE(('e::len, 'f::len) IEEE.float) \<Longrightarrow>
   (qcp_round_nearest_even y :: ('e, 'f) IEEE.float) = IEEE.minus_infinity"
  by (simp add: qcp_round_nearest_even_def)

lemma qcp_round_nearest_even_overflow_pos [simp]:
  "IEEE.threshold TYPE(('e::len, 'f::len) IEEE.float) \<le> y \<Longrightarrow>
   (qcp_round_nearest_even y :: ('e, 'f) IEEE.float) = IEEE.plus_infinity"
proof -
  assume pos:
    "IEEE.threshold TYPE(('e, 'f) IEEE.float) \<le> y"
  have not_neg:
    "\<not> y \<le> - IEEE.threshold TYPE(('e, 'f) IEEE.float)"
    using pos qcp_threshold_positive[where 'e='e and 'f='f] by linarith
  show ?thesis
    by (simp only: qcp_round_nearest_even_def if_False not_neg if_True pos)
qed

text \<open>
  These ten equations expose the overflow boundary selected by each Rocq
  rounding mode.  They are deliberately phrased for the raw rounding result:
  the signed-zero wrapper in @{const qcp_round} does not affect any of these
  non-zero boundary values.
\<close>

lemma qcp_round_raw_nearest_even_overflow_neg [simp]:
  "y \<le> - IEEE.threshold TYPE(('e::len, 'f::len) IEEE.float) \<Longrightarrow>
   (qcp_round_raw mode_NE y :: ('e, 'f) IEEE.float) = IEEE.minus_infinity"
  by (simp add: qcp_round_raw_def)

lemma qcp_round_raw_nearest_even_overflow_pos [simp]:
  "IEEE.threshold TYPE(('e::len, 'f::len) IEEE.float) \<le> y \<Longrightarrow>
   (qcp_round_raw mode_NE y :: ('e, 'f) IEEE.float) = IEEE.plus_infinity"
  by (simp add: qcp_round_raw_def)

lemma qcp_round_raw_nearest_away_overflow_neg [simp]:
  "y \<le> - IEEE.threshold TYPE(('e::len, 'f::len) IEEE.float) \<Longrightarrow>
   (qcp_round_raw mode_NA y :: ('e, 'f) IEEE.float) = IEEE.minus_infinity"
  by (simp add: qcp_round_raw_def)

lemma qcp_round_raw_nearest_away_overflow_pos [simp]:
  "IEEE.threshold TYPE(('e::len, 'f::len) IEEE.float) \<le> y \<Longrightarrow>
   (qcp_round_raw mode_NA y :: ('e, 'f) IEEE.float) = IEEE.plus_infinity"
proof -
  assume pos:
    "IEEE.threshold TYPE(('e, 'f) IEEE.float) \<le> y"
  have not_neg:
    "\<not> y \<le> - IEEE.threshold TYPE(('e, 'f) IEEE.float)"
    using pos qcp_threshold_positive[where 'e='e and 'f='f] by linarith
  show ?thesis by (simp add: qcp_round_raw_def pos not_neg)
qed

lemma qcp_round_raw_toward_zero_overflow_neg [simp]:
  "y < - IEEE.largest TYPE(('e::len, 'f::len) IEEE.float) \<Longrightarrow>
   (qcp_round_raw mode_ZR y :: ('e, 'f) IEEE.float) = IEEE.bottomfloat"
  by (simp add: qcp_round_raw_def)

lemma qcp_positive_overflow_not_negative:
  assumes "IEEE.largest TYPE(('e::len, 'f::len) IEEE.float) < y"
  shows "\<not> y < - IEEE.largest TYPE(('e, 'f) IEEE.float)"
  using assms qcp_largest_positive[where 'e='e and 'f='f] by linarith

lemma qcp_round_raw_toward_zero_overflow_pos [simp]:
  "IEEE.largest TYPE(('e::len, 'f::len) IEEE.float) < y \<Longrightarrow>
   (qcp_round_raw mode_ZR y :: ('e, 'f) IEEE.float) = IEEE.topfloat"
  using qcp_positive_overflow_not_negative[where 'e='e and 'f='f and y=y]
  by (simp add: qcp_round_raw_def)

lemma qcp_round_raw_toward_negative_overflow_neg [simp]:
  "y < - IEEE.largest TYPE(('e::len, 'f::len) IEEE.float) \<Longrightarrow>
   (qcp_round_raw mode_DN y :: ('e, 'f) IEEE.float) = IEEE.minus_infinity"
  by (simp add: qcp_round_raw_def)

lemma qcp_round_raw_toward_negative_overflow_pos [simp]:
  "IEEE.largest TYPE(('e::len, 'f::len) IEEE.float) < y \<Longrightarrow>
   (qcp_round_raw mode_DN y :: ('e, 'f) IEEE.float) = IEEE.topfloat"
  using qcp_positive_overflow_not_negative[where 'e='e and 'f='f and y=y]
  by (simp add: qcp_round_raw_def)

lemma qcp_round_raw_toward_positive_overflow_neg [simp]:
  "y < - IEEE.largest TYPE(('e::len, 'f::len) IEEE.float) \<Longrightarrow>
   (qcp_round_raw mode_UP y :: ('e, 'f) IEEE.float) = IEEE.bottomfloat"
  by (simp add: qcp_round_raw_def)

lemma qcp_round_raw_toward_positive_overflow_pos [simp]:
  "IEEE.largest TYPE(('e::len, 'f::len) IEEE.float) < y \<Longrightarrow>
   (qcp_round_raw mode_UP y :: ('e, 'f) IEEE.float) = IEEE.plus_infinity"
  using qcp_positive_overflow_not_negative[where 'e='e and 'f='f and y=y]
  by (simp add: qcp_round_raw_def)

definition qcp_positive_overflow_contract ::
    "(('e::len, 'f::len) IEEE.float) itself \<Rightarrow> bool" where
  "qcp_positive_overflow_contract _ \<longleftrightarrow>
    ((qcp_round_raw mode_NE
       (IEEE.threshold TYPE(('e, 'f) IEEE.float)) :: ('e, 'f) IEEE.float) =
       IEEE.plus_infinity \<and>
     (qcp_round_raw mode_NA
       (IEEE.threshold TYPE(('e, 'f) IEEE.float)) :: ('e, 'f) IEEE.float) =
       IEEE.plus_infinity \<and>
     (qcp_round_raw mode_ZR
       (IEEE.largest TYPE(('e, 'f) IEEE.float) + 1) :: ('e, 'f) IEEE.float) =
       IEEE.topfloat \<and>
     (qcp_round_raw mode_DN
       (IEEE.largest TYPE(('e, 'f) IEEE.float) + 1) :: ('e, 'f) IEEE.float) =
       IEEE.topfloat \<and>
     (qcp_round_raw mode_UP
       (IEEE.largest TYPE(('e, 'f) IEEE.float) + 1) :: ('e, 'f) IEEE.float) =
       IEEE.plus_infinity)"

definition qcp_negative_overflow_contract ::
    "(('e::len, 'f::len) IEEE.float) itself \<Rightarrow> bool" where
  "qcp_negative_overflow_contract _ \<longleftrightarrow>
    ((qcp_round_raw mode_NE
       (- IEEE.threshold TYPE(('e, 'f) IEEE.float)) :: ('e, 'f) IEEE.float) =
       IEEE.minus_infinity \<and>
     (qcp_round_raw mode_NA
       (- IEEE.threshold TYPE(('e, 'f) IEEE.float)) :: ('e, 'f) IEEE.float) =
       IEEE.minus_infinity \<and>
     (qcp_round_raw mode_ZR
       (- IEEE.largest TYPE(('e, 'f) IEEE.float) - 1) :: ('e, 'f) IEEE.float) =
       IEEE.bottomfloat \<and>
     (qcp_round_raw mode_DN
       (- IEEE.largest TYPE(('e, 'f) IEEE.float) - 1) :: ('e, 'f) IEEE.float) =
       IEEE.minus_infinity \<and>
     (qcp_round_raw mode_UP
       (- IEEE.largest TYPE(('e, 'f) IEEE.float) - 1) :: ('e, 'f) IEEE.float) =
       IEEE.bottomfloat)"

lemma qcp_overflow_contracts [simp]:
  "qcp_positive_overflow_contract
     TYPE(('e::len, 'f::len) IEEE.float)"
  "qcp_negative_overflow_contract
     TYPE(('e::len, 'f::len) IEEE.float)"
  by (simp_all add: qcp_positive_overflow_contract_def
      qcp_negative_overflow_contract_def)

lemma qcp_round_raw_overflow_is_mode_complete:
  fixes y :: real
  assumes neg_nearest:
      "y \<le> - IEEE.threshold TYPE(('e::len, 'f::len) IEEE.float)"
    and neg_directed:
      "y < - IEEE.largest TYPE(('e, 'f) IEEE.float)"
  shows
    "(qcp_round_raw mode_NE y :: ('e, 'f) IEEE.float) = IEEE.minus_infinity \<and>
     (qcp_round_raw mode_NA y :: ('e, 'f) IEEE.float) = IEEE.minus_infinity \<and>
     (qcp_round_raw mode_ZR y :: ('e, 'f) IEEE.float) = IEEE.bottomfloat \<and>
     (qcp_round_raw mode_DN y :: ('e, 'f) IEEE.float) = IEEE.minus_infinity \<and>
     (qcp_round_raw mode_UP y :: ('e, 'f) IEEE.float) = IEEE.bottomfloat"
  using assms by simp

section \<open>Arithmetic with QCP's canonical NaN policy\<close>

definition qcp_add ::
    "mode \<Rightarrow> ('e::len, 'f::len) IEEE.float \<Rightarrow> ('e, 'f) IEEE.float
      \<Rightarrow> ('e, 'f) IEEE.float" where
  "qcp_add m a b =
     (if IEEE.is_nan a \<or> IEEE.is_nan b \<or>
         (IEEE.is_infinity a \<and> IEEE.is_infinity b \<and> IEEE.sign a \<noteq> IEEE.sign b)
      then qcp_canonical_nan
      else if IEEE.is_infinity a then a
      else if IEEE.is_infinity b then b
      else IEEE.zerosign
        (if IEEE.is_zero a \<and> IEEE.is_zero b \<and> IEEE.sign a = IEEE.sign b
         then IEEE.sign a else if m = mode_DN then 1 else 0)
        (qcp_round_raw m (IEEE.valof a + IEEE.valof b)))"

definition qcp_sub ::
    "mode \<Rightarrow> ('e::len, 'f::len) IEEE.float \<Rightarrow> ('e, 'f) IEEE.float
      \<Rightarrow> ('e, 'f) IEEE.float" where
  "qcp_sub m a b = qcp_add m a (- b)"

definition qcp_mul ::
    "mode \<Rightarrow> ('e::len, 'f::len) IEEE.float \<Rightarrow> ('e, 'f) IEEE.float
      \<Rightarrow> ('e, 'f) IEEE.float" where
  "qcp_mul m a b =
     (if IEEE.is_nan a \<or> IEEE.is_nan b \<or>
         (IEEE.is_zero a \<and> IEEE.is_infinity b) \<or>
         (IEEE.is_infinity a \<and> IEEE.is_zero b)
      then qcp_canonical_nan
      else if IEEE.is_infinity a \<or> IEEE.is_infinity b
      then if IEEE.sign a = IEEE.sign b then IEEE.plus_infinity else IEEE.minus_infinity
      else IEEE.zerosign (if IEEE.sign a = IEEE.sign b then 0 else 1)
        (qcp_round_raw m (IEEE.valof a * IEEE.valof b)))"

definition qcp_div ::
    "mode \<Rightarrow> ('e::len, 'f::len) IEEE.float \<Rightarrow> ('e, 'f) IEEE.float
      \<Rightarrow> ('e, 'f) IEEE.float" where
  "qcp_div m a b =
     (if IEEE.is_nan a \<or> IEEE.is_nan b \<or>
         (IEEE.is_zero a \<and> IEEE.is_zero b) \<or>
         (IEEE.is_infinity a \<and> IEEE.is_infinity b)
      then qcp_canonical_nan
      else if IEEE.is_infinity a \<or> IEEE.is_zero b
      then if IEEE.sign a = IEEE.sign b then IEEE.plus_infinity else IEEE.minus_infinity
      else if IEEE.is_infinity b
      then if IEEE.sign a = IEEE.sign b then 0 else - 0
      else IEEE.zerosign (if IEEE.sign a = IEEE.sign b then 0 else 1)
        (qcp_round_raw m (IEEE.valof a / IEEE.valof b)))"

definition qcp_neg ::
    "('e::len, 'f::len) IEEE.float \<Rightarrow> ('e, 'f) IEEE.float" where
  "qcp_neg x = (if IEEE.is_nan x then qcp_canonical_nan else - x)"

lemma qcp_add_opposite_infinities [simp]:
  "qcp_add m (IEEE.plus_infinity :: ('e::len, 'f::len) IEEE.float)
     IEEE.minus_infinity = qcp_canonical_nan"
  by (simp add: qcp_add_def IEEE.is_nan_def IEEE.is_infinity_def
      IEEE.emax_def)

lemma qcp_div_zero_zero [simp]:
  "qcp_div m (0 :: ('e::len, 'f::len) IEEE.float) 0 = qcp_canonical_nan"
  by (simp add: qcp_div_def IEEE.is_nan_def IEEE.is_zero_def
      IEEE.is_infinity_def IEEE.emax_def)

section \<open>Unbounded Flocq-style binary rounding properties\<close>

lemma qcp_scale2_powr:
  "qcp_scale2 e = 2 powr (of_int e :: real)"
  by (simp add: qcp_scale2_def powr_real_of_int)

lemma qcp_scale2_pos [simp]: "0 < qcp_scale2 e"
  by (simp add: qcp_scale2_powr)

lemma qcp_scale2_add:
  "qcp_scale2 (e + d) = qcp_scale2 e * qcp_scale2 d"
  by (simp add: qcp_scale2_powr powr_add)

lemma qcp_scale2_succ:
  "qcp_scale2 (e + 1) = 2 * qcp_scale2 e"
  by (simp add: qcp_scale2_powr powr_add)

lemma qcp_binary_exponent_bounds:
  assumes "x \<noteq> 0"
  shows "qcp_scale2 (qcp_binary_exponent x - 1) \<le> \<bar>x\<bar>"
    and "\<bar>x\<bar> < qcp_scale2 (qcp_binary_exponent x)"
proof -
  have xpos: "0 < \<bar>x\<bar>" using assms by simp
  have bounds:
    "(2::real) powr (of_int (floor (log 2 \<bar>x\<bar>))) \<le> \<bar>x\<bar> \<and>
     \<bar>x\<bar> < 2 powr (of_int (floor (log 2 \<bar>x\<bar>) + 1))"
    using floor_log_eq_powr_iff[of "\<bar>x\<bar>" 2 "floor (log 2 \<bar>x\<bar>)"] xpos
    by simp
  then show "qcp_scale2 (qcp_binary_exponent x - 1) \<le> \<bar>x\<bar>"
    by (simp add: qcp_scale2_powr qcp_binary_exponent_def assms)
  from bounds show "\<bar>x\<bar> < qcp_scale2 (qcp_binary_exponent x)"
    by (simp add: qcp_scale2_powr qcp_binary_exponent_def assms)
qed

lemma qcp_round_int_modes [simp]:
  "qcp_round_int mode_ZR x = (if 0 \<le> x then floor x else ceiling x)"
  "qcp_round_int mode_DN x = floor x"
  "qcp_round_int mode_UP x = ceiling x"
  "qcp_round_int mode_NA x =
     (let lo = floor x; hi = ceiling x
      in if x - of_int lo < of_int hi - x then lo
         else if of_int hi - x < x - of_int lo then hi
         else if x < 0 then lo else hi)"
  "qcp_round_int mode_NE x =
     (let lo = floor x; hi = ceiling x
      in if x - of_int lo < of_int hi - x then lo
         else if of_int hi - x < x - of_int lo then hi
         else if even lo then lo else hi)"
  by (simp_all add: qcp_round_int_def)

lemma qcp_round_int_exact [simp]:
  "qcp_round_int m (of_int z) = z"
  by (cases m; simp add: qcp_round_int_def)

lemma qcp_half_floor_ceiling [simp]:
  "\<lfloor>-(1 / 2 :: real)\<rfloor> = -1"
  "\<lceil>-(1 / 2 :: real)\<rceil> = 0"
  "\<lceil>(1 / 2 :: real)\<rceil> = 1"
  subgoal by (rule floor_unique; simp)
  subgoal by (rule ceiling_unique; simp)
  subgoal by (rule ceiling_unique; simp)
  done

lemma qcp_round_int_halfway_receipts:
  "qcp_round_int mode_NE (1 / 2) = 0"
  "qcp_round_int mode_NE (3 / 2) = 2"
  "qcp_round_int mode_NE (- 1 / 2) = 0"
  "qcp_round_int mode_NE (- 3 / 2) = - 2"
  "qcp_round_int mode_NA (1 / 2) = 1"
  "qcp_round_int mode_NA (- 1 / 2) = - 1"
  "qcp_round_int mode_ZR (3 / 2) = 1"
  "qcp_round_int mode_ZR (- 3 / 2) = - 1"
  "qcp_round_int mode_DN (3 / 2) = 1"
  "qcp_round_int mode_DN (- 3 / 2) = - 2"
  "qcp_round_int mode_UP (3 / 2) = 2"
  "qcp_round_int mode_UP (- 3 / 2) = - 1"
  by (simp_all add: qcp_round_int_def)

end
