theory FloatLib_Test
  imports SimpleC_SL.FloatLib
begin

text \<open>
  These tests mention only the public names mirrored from Rocq FloatLib.  The
  proofs may use support lemmas from the AFP compatibility layer, but the
  statements deliberately expose the observable bit pattern or predicate.
\<close>

section \<open>Bit-pattern round trips\<close>

lemma fp32_all_integer_bits_round_trip:
  "bits_of_fp32 (fp32_of_bits z) = z mod 2^32"
  by simp

lemma fp64_all_integer_bits_round_trip:
  "bits_of_fp64 (fp64_of_bits z) = z mod 2^64"
  by simp

lemma fp128_all_integer_bits_round_trip:
  "bits_of_fp128 (fp128_of_bits z) = z mod 2^128"
  by simp

lemma distinguished_zero_bit_patterns:
  "bits_of_fp32 fp32_zero = 0 \<and>
   bits_of_fp32 fp32_neg_zero = 2^31 \<and>
   bits_of_fp64 fp64_zero = 0 \<and>
   bits_of_fp64 fp64_neg_zero = 2^63 \<and>
   bits_of_fp128 fp128_zero = 0 \<and>
   bits_of_fp128 fp128_neg_zero = 2^127"
  by (simp add: fp32_zero_def fp32_neg_zero_def fp64_zero_def
      fp64_neg_zero_def fp128_zero_def fp128_neg_zero_def)

lemma distinguished_boundary_bit_patterns:
  "bits_of_fp32 FLT_MIN = 8388608 \<and>
   bits_of_fp32 FLT_MAX = 2139095039 \<and>
   bits_of_fp64 DBL_MIN = 4503599627370496 \<and>
   bits_of_fp64 DBL_MAX = 9218868437227405311 \<and>
   bits_of_fp128 LDBL_MIN = 2^112 \<and>
   bits_of_fp128 LDBL_MAX = 2^127 - 2^112"
  by (simp add: FLT_MIN_def FLT_MAX_def DBL_MIN_def DBL_MAX_def
      LDBL_MIN_def LDBL_MAX_def)

section \<open>Special values and the QCP NaN policy\<close>

lemma canonical_nan_bit_patterns:
  "bits_of_fp32 fp32_nan = 2139095041 \<and>
   bits_of_fp64 fp64_nan = 9218868437227405313 \<and>
   bits_of_fp128 fp128_nan = 2^127 - 2^112 + 1"
  by simp

lemma canonical_nan_classification:
  "fp32_isNaN fp32_nan \<and>
   fp64_isNaN fp64_nan \<and>
   fp128_isNaN fp128_nan"
  by (simp add: fp32_nan_def fp64_nan_def fp128_nan_def
      fp32_isNaN_def fp64_isNaN_def fp128_isNaN_def)

lemma infinities_are_classified:
  "fp32_isInf fp32_pos_infinity \<and> fp32_isInf fp32_neg_infinity \<and>
   fp64_isInf fp64_pos_infinity \<and> fp64_isInf fp64_neg_infinity \<and>
   fp128_isInf fp128_pos_infinity \<and> fp128_isInf fp128_neg_infinity"
  by (simp add: fp32_pos_infinity_def fp32_neg_infinity_def
      fp64_pos_infinity_def fp64_neg_infinity_def
      fp128_pos_infinity_def fp128_neg_infinity_def
      fp32_isInf_def fp64_isInf_def fp128_isInf_def
      IEEE.is_infinity_def IEEE.emax_def unat_minus_one_word)

lemma invalid_fp32_add_uses_the_canonical_nan:
  "bits_of_fp32 (fp32_add fp32_pos_infinity fp32_neg_infinity) =
   bits_of_fp32 fp32_nan"
  using fp32_invalid_add_is_canonical_nan by simp

lemma zero_divided_by_zero_uses_the_canonical_nan:
  "bits_of_fp32 (fp32_div fp32_zero fp32_zero) = bits_of_fp32 fp32_nan \<and>
   bits_of_fp64 (fp64_div fp64_zero fp64_zero) = bits_of_fp64 fp64_nan"
  using fp32_zero_div_zero_is_canonical_nan fp64_zero_div_zero_is_canonical_nan
  by simp

lemma all_formats_invalid_operations_have_canonical_nan_bits:
  "bits_of_fp32 (fp32_add fp32_pos_infinity fp32_neg_infinity) =
      bits_of_fp32 fp32_nan \<and>
   bits_of_fp64 (fp64_add fp64_pos_infinity fp64_neg_infinity) =
      bits_of_fp64 fp64_nan \<and>
   bits_of_fp128 (fp128_add fp128_pos_infinity fp128_neg_infinity) =
      bits_of_fp128 fp128_nan \<and>
   bits_of_fp32 (fp32_mul fp32_zero fp32_pos_infinity) = bits_of_fp32 fp32_nan \<and>
   bits_of_fp64 (fp64_mul fp64_zero fp64_pos_infinity) = bits_of_fp64 fp64_nan \<and>
   bits_of_fp128 (fp128_mul fp128_zero fp128_pos_infinity) = bits_of_fp128 fp128_nan \<and>
   bits_of_fp32 (fp32_div fp32_pos_infinity fp32_pos_infinity) = bits_of_fp32 fp32_nan \<and>
   bits_of_fp64 (fp64_div fp64_pos_infinity fp64_pos_infinity) = bits_of_fp64 fp64_nan \<and>
   bits_of_fp128 (fp128_div fp128_pos_infinity fp128_pos_infinity) = bits_of_fp128 fp128_nan"
  by (simp add: fp32_add_def fp64_add_def fp128_add_def
      fp32_mul_def fp64_mul_def fp128_mul_def
      fp32_div_def fp64_div_def fp128_div_def
      fp32_zero_def fp64_zero_def fp128_zero_def
      fp32_pos_infinity_def fp64_pos_infinity_def fp128_pos_infinity_def
      fp32_neg_infinity_def fp64_neg_infinity_def fp128_neg_infinity_def
      fp32_nan_def fp64_nan_def fp128_nan_def qcp_add_def qcp_mul_def qcp_div_def
      IEEE.is_nan_def IEEE.is_zero_def IEEE.is_infinity_def IEEE.emax_def)

section \<open>Comparison\<close>

lemma signed_zeros_compare_equal:
  "fp32_compare fp32_zero fp32_neg_zero = Some RocqDatatypes.Eq \<and>
   fp64_compare fp64_zero fp64_neg_zero = Some RocqDatatypes.Eq \<and>
   fp128_compare fp128_zero fp128_neg_zero = Some RocqDatatypes.Eq"
  by (simp add: fp32_compare_def fp64_compare_def fp128_compare_def
      fp32_zero_def fp32_neg_zero_def fp64_zero_def fp64_neg_zero_def
      fp128_zero_def fp128_neg_zero_def)

lemma nan_comparison_is_unordered:
  "fp32_compare fp32_nan fp32_zero = None \<and>
   fp64_compare fp64_nan fp64_zero = None \<and>
   fp128_compare fp128_nan fp128_zero = None"
  by (simp add: fp32_compare_def fp64_compare_def fp128_compare_def
      fp32_nan_def fp64_nan_def fp128_nan_def
      fp32_zero_def fp64_zero_def fp128_zero_def)

lemma nan_is_ne_but_not_ordered:
  "fp32_ne fp32_nan fp32_zero \<and>
   \<not> fp32_eq fp32_nan fp32_zero \<and>
   \<not> fp32_lt fp32_nan fp32_zero \<and>
   \<not> fp32_le fp32_nan fp32_zero \<and>
   \<not> fp32_gt fp32_nan fp32_zero \<and>
   \<not> fp32_ge fp32_nan fp32_zero"
  by (simp add: fp32_ne_def fp32_eq_def fp32_lt_def fp32_le_def
      fp32_gt_def fp32_ge_def nan_comparison_is_unordered)

section \<open>Rounding boundaries\<close>

lemma minimum_positive_subnormals_are_preserved:
  "bits_of_fp32 (fp32_of_bits 1) = 1 \<and> fp32_isFinite (fp32_of_bits 1) \<and>
   bits_of_fp64 (fp64_of_bits 1) = 1 \<and> fp64_isFinite (fp64_of_bits 1) \<and>
   bits_of_fp128 (fp128_of_bits 1) = 1 \<and> fp128_isFinite (fp128_of_bits 1)"
  using minimum_positive_subnormal_receipts
  by (simp add: fp32_isFinite_def fp64_isFinite_def fp128_isFinite_def
      IEEE.is_finite_def)

lemma nearest_even_overflow_has_exact_infinity_bits:
  "bits_of_fp32 (fp32_of_real (IEEE.threshold TYPE(fp32))) = 2139095040 \<and>
   bits_of_fp64 (fp64_of_real (IEEE.threshold TYPE(fp64))) =
     9218868437227405312 \<and>
   bits_of_fp128 (fp128_of_real (IEEE.threshold TYPE(fp128))) =
     2^127 - 2^112 \<and>
   bits_of_fp32 (fp32_of_real (- IEEE.threshold TYPE(fp32))) = 4286578688 \<and>
   bits_of_fp64 (fp64_of_real (- IEEE.threshold TYPE(fp64))) =
     18442240474082181120 \<and>
   bits_of_fp128 (fp128_of_real (- IEEE.threshold TYPE(fp128))) =
     2^128 - 2^112"
  using fp_of_real_nearest_even_overflow infinity_and_extreme_finite_bit_patterns
  by simp

lemma fp32_all_five_modes_have_the_expected_positive_overflow_result:
  "qcp_bits_of_float
      (qcp_round_raw mode_NE (IEEE.threshold TYPE(fp32)) :: fp32) = 2139095040 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_NA (IEEE.threshold TYPE(fp32)) :: fp32) = 2139095040 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_ZR (IEEE.largest TYPE(fp32) + 1) :: fp32) = 2139095039 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_DN (IEEE.largest TYPE(fp32) + 1) :: fp32) = 2139095039 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_UP (IEEE.largest TYPE(fp32) + 1) :: fp32) = 2139095040"
  by simp

lemma fp32_all_five_modes_have_the_expected_negative_overflow_result:
  "qcp_bits_of_float
      (qcp_round_raw mode_NE (- IEEE.threshold TYPE(fp32)) :: fp32) = 4286578688 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_NA (- IEEE.threshold TYPE(fp32)) :: fp32) = 4286578688 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_ZR (- IEEE.largest TYPE(fp32) - 1) :: fp32) = 4286578687 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_DN (- IEEE.largest TYPE(fp32) - 1) :: fp32) = 4286578688 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_UP (- IEEE.largest TYPE(fp32) - 1) :: fp32) = 4286578687"
  by simp

lemma fp64_all_five_modes_have_exact_overflow_bits:
  "qcp_bits_of_float
      (qcp_round_raw mode_NE (IEEE.threshold TYPE(fp64)) :: fp64) =
        9218868437227405312 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_NA (IEEE.threshold TYPE(fp64)) :: fp64) =
        9218868437227405312 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_ZR (IEEE.largest TYPE(fp64) + 1) :: fp64) =
        9218868437227405311 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_DN (IEEE.largest TYPE(fp64) + 1) :: fp64) =
        9218868437227405311 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_UP (IEEE.largest TYPE(fp64) + 1) :: fp64) =
        9218868437227405312 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_NE (- IEEE.threshold TYPE(fp64)) :: fp64) =
        18442240474082181120 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_NA (- IEEE.threshold TYPE(fp64)) :: fp64) =
        18442240474082181120 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_ZR (- IEEE.largest TYPE(fp64) - 1) :: fp64) =
        18442240474082181119 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_DN (- IEEE.largest TYPE(fp64) - 1) :: fp64) =
        18442240474082181120 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_UP (- IEEE.largest TYPE(fp64) - 1) :: fp64) =
        18442240474082181119"
  by simp

lemma fp128_all_five_modes_have_exact_overflow_bits:
  "qcp_bits_of_float
      (qcp_round_raw mode_NE (IEEE.threshold TYPE(fp128)) :: fp128) =
        2^127 - 2^112 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_NA (IEEE.threshold TYPE(fp128)) :: fp128) =
        2^127 - 2^112 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_ZR (IEEE.largest TYPE(fp128) + 1) :: fp128) =
        2^127 - 2^112 - 1 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_DN (IEEE.largest TYPE(fp128) + 1) :: fp128) =
        2^127 - 2^112 - 1 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_UP (IEEE.largest TYPE(fp128) + 1) :: fp128) =
        2^127 - 2^112 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_NE (- IEEE.threshold TYPE(fp128)) :: fp128) =
        2^128 - 2^112 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_NA (- IEEE.threshold TYPE(fp128)) :: fp128) =
        2^128 - 2^112 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_ZR (- IEEE.largest TYPE(fp128) - 1) :: fp128) =
        2^128 - 2^112 - 1 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_DN (- IEEE.largest TYPE(fp128) - 1) :: fp128) =
        2^128 - 2^112 \<and>
   qcp_bits_of_float
      (qcp_round_raw mode_UP (- IEEE.largest TYPE(fp128) - 1) :: fp128) =
        2^128 - 2^112 - 1"
  by simp

lemma all_three_formats_satisfy_both_five_mode_overflow_contracts:
  "qcp_positive_overflow_contract TYPE(fp32) \<and>
   qcp_negative_overflow_contract TYPE(fp32) \<and>
   qcp_positive_overflow_contract TYPE(fp64) \<and>
   qcp_negative_overflow_contract TYPE(fp64) \<and>
   qcp_positive_overflow_contract TYPE(fp128) \<and>
   qcp_negative_overflow_contract TYPE(fp128)"
  by simp

lemma all_rounding_modes_have_fixed_halfway_direction:
  "qcp_round_int mode_NE (1 / 2) = 0 \<and>
   qcp_round_int mode_NE (3 / 2) = 2 \<and>
   qcp_round_int mode_NE (- 1 / 2) = 0 \<and>
   qcp_round_int mode_NE (- 3 / 2) = - 2 \<and>
   qcp_round_int mode_NA (1 / 2) = 1 \<and>
   qcp_round_int mode_NA (- 1 / 2) = - 1 \<and>
   qcp_round_int mode_ZR (- 3 / 2) = - 1 \<and>
   qcp_round_int mode_DN (- 3 / 2) = - 2 \<and>
   qcp_round_int mode_UP (- 3 / 2) = - 1"
  using qcp_round_int_halfway_receipts by simp

lemma binary32_halfway_mantissas_have_exact_even_and_directed_results:
  "qcp_round_int mode_NE (of_int (2^23) + 1/2) = 2^23 \<and>
   qcp_round_int mode_NE (of_int (2^23) + 3/2) = 2^23 + 2 \<and>
   qcp_round_int mode_NA (of_int (2^23) + 1/2) = 2^23 + 1 \<and>
   qcp_round_int mode_ZR (of_int (2^23) + 1/2) = 2^23 \<and>
   qcp_round_int mode_DN (of_int (2^23) + 1/2) = 2^23 \<and>
   qcp_round_int mode_UP (of_int (2^23) + 1/2) = 2^23 + 1"
  by (simp add: qcp_round_int_def Let_def)

lemma binary64_halfway_mantissas_have_exact_even_and_directed_results:
  "qcp_round_int mode_NE (of_int (2^52) + 1/2) = 2^52 \<and>
   qcp_round_int mode_NE (of_int (2^52) + 3/2) = 2^52 + 2 \<and>
   qcp_round_int mode_NA (of_int (2^52) + 1/2) = 2^52 + 1 \<and>
   qcp_round_int mode_ZR (of_int (2^52) + 1/2) = 2^52 \<and>
   qcp_round_int mode_DN (of_int (2^52) + 1/2) = 2^52 \<and>
   qcp_round_int mode_UP (of_int (2^52) + 1/2) = 2^52 + 1"
  by (simp add: qcp_round_int_def Let_def)

lemma binary128_halfway_mantissas_have_exact_even_and_directed_results:
  "qcp_round_int mode_NE (of_int (2^112) + 1/2) = 2^112 \<and>
   qcp_round_int mode_NE (of_int (2^112) + 3/2) = 2^112 + 2 \<and>
   qcp_round_int mode_NA (of_int (2^112) + 1/2) = 2^112 + 1 \<and>
   qcp_round_int mode_ZR (of_int (2^112) + 1/2) = 2^112 \<and>
   qcp_round_int mode_DN (of_int (2^112) + 1/2) = 2^112 \<and>
   qcp_round_int mode_UP (of_int (2^112) + 1/2) = 2^112 + 1"
  by (simp add: qcp_round_int_def Let_def)

lemma half_minimum_subnormal_uses_each_rounding_direction:
  "qcp_round_int mode_NE (1/2) = 0 \<and>
   qcp_round_int mode_NA (1/2) = 1 \<and>
   qcp_round_int mode_ZR (1/2) = 0 \<and>
   qcp_round_int mode_DN (1/2) = 0 \<and>
   qcp_round_int mode_UP (1/2) = 1 \<and>
   qcp_round_int mode_NE (-1/2) = 0 \<and>
   qcp_round_int mode_NA (-1/2) = -1 \<and>
   qcp_round_int mode_ZR (-1/2) = 0 \<and>
   qcp_round_int mode_DN (-1/2) = -1 \<and>
   qcp_round_int mode_UP (-1/2) = 0"
  by (simp add: qcp_round_int_def Let_def)

lemma nearest_even_is_exact_on_each_formats_minimum_subnormal_value:
  "IEEE.valof
      (qcp_round_nearest_even (IEEE.valof (fp32_of_bits 1)) :: fp32) =
       IEEE.valof (fp32_of_bits 1) \<and>
   IEEE.valof
      (qcp_round_nearest_even (IEEE.valof (fp64_of_bits 1)) :: fp64) =
       IEEE.valof (fp64_of_bits 1) \<and>
   IEEE.valof
      (qcp_round_nearest_even (IEEE.valof (fp128_of_bits 1)) :: fp128) =
       IEEE.valof (fp128_of_bits 1)"
  unfolding fp32_of_bits_def fp64_of_bits_def fp128_of_bits_def
  by (intro conjI;
      rule qcp_round_nearest_even_exact_minimum_subnormal;
      simp add: IEEE.bias_def)

text \<open>
  Nearest-even is constructed from the deterministic Flocq-style integer
  rounding result and AFP's finite-float encoder.  The format-bound proof
  establishes that every value strictly inside the overflow threshold is
  representable in binary32, binary64 and binary128; no closest-candidate
  choice is involved.
\<close>

end
