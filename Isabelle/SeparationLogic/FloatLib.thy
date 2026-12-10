theory FloatLib
  imports CompCert_Lib.Integers "./Support/Float_Representation"
begin

text \<open>
  Mirror of @{file "../../Rocq/SeparationLogic/FloatLib.v"}.

  The public declarations below follow the Rocq source order.  IEEE storage,
  classification and real valuation come from AFP.  The project adapter keeps
  Rocq's fixed NaN result (positive sign, payload one) and supplies a
  nearest-even selector that does not use AFP's FIXME-marked generic tie rule.
\<close>

type_synonym fp32 = qcp_ieee32
type_synonym fp64 = qcp_ieee64
type_synonym fp128 = qcp_ieee128

definition fp32_nan_payload :: positive where "fp32_nan_payload = Num.One"
lemma fp32_nan_payload_valid:
  "qcp_nan_pl 24 fp32_nan_payload"
  by (simp add: fp32_nan_payload_def qcp_nan_pl_def)

definition fp64_nan_payload :: positive where "fp64_nan_payload = Num.One"
lemma fp64_nan_payload_valid:
  "qcp_nan_pl 53 fp64_nan_payload"
  by (simp add: fp64_nan_payload_def qcp_nan_pl_def)

definition fp128_nan_payload :: positive where "fp128_nan_payload = Num.One"
lemma fp128_nan_payload_valid:
  "qcp_nan_pl 113 fp128_nan_payload"
  by (simp add: fp128_nan_payload_def qcp_nan_pl_def)

definition fp32_nan :: fp32 where "fp32_nan = qcp_canonical_nan"
definition fp64_nan :: fp64 where "fp64_nan = qcp_canonical_nan"
definition fp128_nan :: fp128 where "fp128_nan = qcp_canonical_nan"

lemma bits_of_fp32_nan_support:
  "qcp_bits_of_float fp32_nan = 2139095041"
  by (simp add: fp32_nan_def qcp_bits_of_float_def power_add)

lemma bits_of_fp64_nan_support:
  "qcp_bits_of_float fp64_nan = 9218868437227405313"
  by (simp add: fp64_nan_def qcp_bits_of_float_def power_add)

lemma bits_of_fp128_nan_support:
  "qcp_bits_of_float fp128_nan = 2 ^ 127 - 2 ^ 112 + 1"
  by (simp add: fp128_nan_def qcp_bits_of_float_def power_add)

definition fp32_unary_nan :: "fp32 \<Rightarrow> fp32" where
  "fp32_unary_nan _ = fp32_nan"
definition fp64_unary_nan :: "fp64 \<Rightarrow> fp64" where
  "fp64_unary_nan _ = fp64_nan"
definition fp128_unary_nan :: "fp128 \<Rightarrow> fp128" where
  "fp128_unary_nan _ = fp128_nan"

definition fp32_binary_nan :: "fp32 \<Rightarrow> fp32 \<Rightarrow> fp32" where
  "fp32_binary_nan _ _ = fp32_nan"
definition fp64_binary_nan :: "fp64 \<Rightarrow> fp64 \<Rightarrow> fp64" where
  "fp64_binary_nan _ _ = fp64_nan"
definition fp128_binary_nan :: "fp128 \<Rightarrow> fp128 \<Rightarrow> fp128" where
  "fp128_binary_nan _ _ = fp128_nan"

text \<open>Proof-payload receipts for the six source sigma-valued NaN handlers.
  Erasing the proof component does not erase its result invariant.\<close>
lemma fp32_unary_nan_valid: "IEEE.is_nan (fp32_unary_nan x)"
  by (simp add: fp32_unary_nan_def fp32_nan_def)
lemma fp64_unary_nan_valid: "IEEE.is_nan (fp64_unary_nan x)"
  by (simp add: fp64_unary_nan_def fp64_nan_def)
lemma fp128_unary_nan_valid: "IEEE.is_nan (fp128_unary_nan x)"
  by (simp add: fp128_unary_nan_def fp128_nan_def)
lemma fp32_binary_nan_valid: "IEEE.is_nan (fp32_binary_nan x y)"
  by (simp add: fp32_binary_nan_def fp32_nan_def)
lemma fp64_binary_nan_valid: "IEEE.is_nan (fp64_binary_nan x y)"
  by (simp add: fp64_binary_nan_def fp64_nan_def)
lemma fp128_binary_nan_valid: "IEEE.is_nan (fp128_binary_nan x y)"
  by (simp add: fp128_binary_nan_def fp128_nan_def)

definition fp32_add :: "fp32 \<Rightarrow> fp32 \<Rightarrow> fp32" where
  "fp32_add = qcp_add mode_NE"
definition fp32_sub :: "fp32 \<Rightarrow> fp32 \<Rightarrow> fp32" where
  "fp32_sub = qcp_sub mode_NE"
definition fp32_mul :: "fp32 \<Rightarrow> fp32 \<Rightarrow> fp32" where
  "fp32_mul = qcp_mul mode_NE"
definition fp32_div :: "fp32 \<Rightarrow> fp32 \<Rightarrow> fp32" where
  "fp32_div = qcp_div mode_NE"
definition fp32_neg :: "fp32 \<Rightarrow> fp32" where
  "fp32_neg = qcp_neg"

definition fp64_add :: "fp64 \<Rightarrow> fp64 \<Rightarrow> fp64" where
  "fp64_add = qcp_add mode_NE"
definition fp64_sub :: "fp64 \<Rightarrow> fp64 \<Rightarrow> fp64" where
  "fp64_sub = qcp_sub mode_NE"
definition fp64_mul :: "fp64 \<Rightarrow> fp64 \<Rightarrow> fp64" where
  "fp64_mul = qcp_mul mode_NE"
definition fp64_div :: "fp64 \<Rightarrow> fp64 \<Rightarrow> fp64" where
  "fp64_div = qcp_div mode_NE"
definition fp64_neg :: "fp64 \<Rightarrow> fp64" where
  "fp64_neg = qcp_neg"

definition fp128_add :: "fp128 \<Rightarrow> fp128 \<Rightarrow> fp128" where
  "fp128_add = qcp_add mode_NE"
definition fp128_sub :: "fp128 \<Rightarrow> fp128 \<Rightarrow> fp128" where
  "fp128_sub = qcp_sub mode_NE"
definition fp128_mul :: "fp128 \<Rightarrow> fp128 \<Rightarrow> fp128" where
  "fp128_mul = qcp_mul mode_NE"
definition fp128_div :: "fp128 \<Rightarrow> fp128 \<Rightarrow> fp128" where
  "fp128_div = qcp_div mode_NE"
definition fp128_neg :: "fp128 \<Rightarrow> fp128" where
  "fp128_neg = qcp_neg"

definition fp32_isFinite :: "fp32 \<Rightarrow> bool" where
  "fp32_isFinite = IEEE.is_finite"
definition fp64_isFinite :: "fp64 \<Rightarrow> bool" where
  "fp64_isFinite = IEEE.is_finite"
definition fp128_isFinite :: "fp128 \<Rightarrow> bool" where
  "fp128_isFinite = IEEE.is_finite"

definition fp32_isNaN :: "fp32 \<Rightarrow> bool" where
  "fp32_isNaN = IEEE.is_nan"
definition fp64_isNaN :: "fp64 \<Rightarrow> bool" where
  "fp64_isNaN = IEEE.is_nan"
definition fp128_isNaN :: "fp128 \<Rightarrow> bool" where
  "fp128_isNaN = IEEE.is_nan"

definition fp32_isInf :: "fp32 \<Rightarrow> bool" where
  "fp32_isInf = IEEE.is_infinity"
definition fp64_isInf :: "fp64 \<Rightarrow> bool" where
  "fp64_isInf = IEEE.is_infinity"
definition fp128_isInf :: "fp128 \<Rightarrow> bool" where
  "fp128_isInf = IEEE.is_infinity"

definition fp32_compare ::
    "fp32 \<Rightarrow> fp32 \<Rightarrow> RocqDatatypes.comparison option" where
  "fp32_compare = qcp_compare"
definition fp64_compare ::
    "fp64 \<Rightarrow> fp64 \<Rightarrow> RocqDatatypes.comparison option" where
  "fp64_compare = qcp_compare"
definition fp128_compare ::
    "fp128 \<Rightarrow> fp128 \<Rightarrow> RocqDatatypes.comparison option" where
  "fp128_compare = qcp_compare"

definition fp32_eq where
  "fp32_eq x y \<longleftrightarrow> fp32_compare x y = Some RocqDatatypes.Eq"
definition fp32_ne where
  "fp32_ne x y \<longleftrightarrow> fp32_compare x y \<noteq> Some RocqDatatypes.Eq"
definition fp32_lt where
  "fp32_lt x y \<longleftrightarrow> fp32_compare x y = Some RocqDatatypes.Lt"
definition fp32_le where
  "fp32_le x y \<longleftrightarrow>
    fp32_compare x y \<in> {Some RocqDatatypes.Lt, Some RocqDatatypes.Eq}"
definition fp32_gt where
  "fp32_gt x y \<longleftrightarrow> fp32_compare x y = Some RocqDatatypes.Gt"
definition fp32_ge where
  "fp32_ge x y \<longleftrightarrow>
    fp32_compare x y \<in> {Some RocqDatatypes.Gt, Some RocqDatatypes.Eq}"

definition fp64_eq where
  "fp64_eq x y \<longleftrightarrow> fp64_compare x y = Some RocqDatatypes.Eq"
definition fp64_ne where
  "fp64_ne x y \<longleftrightarrow> fp64_compare x y \<noteq> Some RocqDatatypes.Eq"
definition fp64_lt where
  "fp64_lt x y \<longleftrightarrow> fp64_compare x y = Some RocqDatatypes.Lt"
definition fp64_le where
  "fp64_le x y \<longleftrightarrow>
    fp64_compare x y \<in> {Some RocqDatatypes.Lt, Some RocqDatatypes.Eq}"
definition fp64_gt where
  "fp64_gt x y \<longleftrightarrow> fp64_compare x y = Some RocqDatatypes.Gt"
definition fp64_ge where
  "fp64_ge x y \<longleftrightarrow>
    fp64_compare x y \<in> {Some RocqDatatypes.Gt, Some RocqDatatypes.Eq}"

definition fp128_eq where
  "fp128_eq x y \<longleftrightarrow> fp128_compare x y = Some RocqDatatypes.Eq"
definition fp128_ne where
  "fp128_ne x y \<longleftrightarrow> fp128_compare x y \<noteq> Some RocqDatatypes.Eq"
definition fp128_lt where
  "fp128_lt x y \<longleftrightarrow> fp128_compare x y = Some RocqDatatypes.Lt"
definition fp128_le where
  "fp128_le x y \<longleftrightarrow>
    fp128_compare x y \<in> {Some RocqDatatypes.Lt, Some RocqDatatypes.Eq}"
definition fp128_gt where
  "fp128_gt x y \<longleftrightarrow> fp128_compare x y = Some RocqDatatypes.Gt"
definition fp128_ge where
  "fp128_ge x y \<longleftrightarrow>
    fp128_compare x y \<in> {Some RocqDatatypes.Gt, Some RocqDatatypes.Eq}"

definition fp32_of_bits :: "int \<Rightarrow> fp32" where
  "fp32_of_bits = qcp_float_of_bits"
definition fp64_of_bits :: "int \<Rightarrow> fp64" where
  "fp64_of_bits = qcp_float_of_bits"
definition fp128_of_bits :: "int \<Rightarrow> fp128" where
  "fp128_of_bits = qcp_float_of_bits"

definition bits_of_fp32 :: "fp32 \<Rightarrow> int" where
  "bits_of_fp32 = qcp_bits_of_float"
definition bits_of_fp64 :: "fp64 \<Rightarrow> int" where
  "bits_of_fp64 = qcp_bits_of_float"
definition bits_of_fp128 :: "fp128 \<Rightarrow> int" where
  "bits_of_fp128 = qcp_bits_of_float"

lemmas bits_of_fp32_nan [simp] =
  bits_of_fp32_nan_support[folded bits_of_fp32_def]
lemmas bits_of_fp64_nan [simp] =
  bits_of_fp64_nan_support[folded bits_of_fp64_def]
lemmas bits_of_fp128_nan [simp] =
  bits_of_fp128_nan_support[folded bits_of_fp128_def]

lemma bits_of_fp32_zero [simp]:
  "bits_of_fp32 (0 :: fp32) = 0"
  by (simp add: bits_of_fp32_def qcp_bits_of_float_def)
lemma bits_of_fp32_minus_zero [simp]:
  "bits_of_fp32 (- 0 :: fp32) = 2 ^ 31"
  by (simp add: bits_of_fp32_def qcp_bits_of_float_def power_add)
lemma bits_of_fp64_zero [simp]:
  "bits_of_fp64 (0 :: fp64) = 0"
  by (simp add: bits_of_fp64_def qcp_bits_of_float_def)
lemma bits_of_fp64_minus_zero [simp]:
  "bits_of_fp64 (- 0 :: fp64) = 2 ^ 63"
  by (simp add: bits_of_fp64_def qcp_bits_of_float_def power_add)
lemma bits_of_fp128_zero [simp]:
  "bits_of_fp128 (0 :: fp128) = 0"
  by (simp add: bits_of_fp128_def qcp_bits_of_float_def)
lemma bits_of_fp128_minus_zero [simp]:
  "bits_of_fp128 (- 0 :: fp128) = 2 ^ 127"
  by (simp add: bits_of_fp128_def qcp_bits_of_float_def power_add)

lemma bits_of_fp32_of_bits [simp]:
  "bits_of_fp32 (fp32_of_bits z) = z mod 2 ^ 32"
  by (simp add: bits_of_fp32_def fp32_of_bits_def qcp_normalized_bits_def
      qcp_modulus_def qcp_word_length_def)

lemma bits_of_fp64_of_bits [simp]:
  "bits_of_fp64 (fp64_of_bits z) = z mod 2 ^ 64"
  by (simp add: bits_of_fp64_def fp64_of_bits_def qcp_normalized_bits_def
      qcp_modulus_def qcp_word_length_def)

lemma bits_of_fp128_of_bits [simp]:
  "bits_of_fp128 (fp128_of_bits z) = z mod 2 ^ 128"
  by (simp add: bits_of_fp128_def fp128_of_bits_def qcp_normalized_bits_def
      qcp_modulus_def qcp_word_length_def)

definition bits_of_float_value :: "fp32 \<Rightarrow> int option" where
  "bits_of_float_value x = Some (bits_of_fp32 x)"
definition bits_of_double_value :: "fp64 \<Rightarrow> int option" where
  "bits_of_double_value x = Some (bits_of_fp64 x)"
definition bits_of_long_double_value :: "fp128 \<Rightarrow> int option" where
  "bits_of_long_double_value x = Some (bits_of_fp128 x)"
definition max_unsigned_128 :: int where "max_unsigned_128 = 2 ^ 128 - 1"

lemma bits_of_float_value_range:
  "bits_of_float_value v = Some z \<Longrightarrow>
   0 \<le> z \<and> z \<le> Int.max_unsigned"
  using IEEE754Compat.qcp_bits_of_float_bounds[of v]
  by (simp add: bits_of_float_value_def bits_of_fp32_def
      qcp_word_length_def Int.max_unsigned_def Int.modulus_def; linarith)

lemma bits_of_double_value_range:
  "bits_of_double_value v = Some z \<Longrightarrow>
   0 \<le> z \<and> z \<le> Int64.max_unsigned"
  using IEEE754Compat.qcp_bits_of_float_bounds[of v]
  by (simp add: bits_of_double_value_def bits_of_fp64_def
      qcp_word_length_def Int64.max_unsigned_def Int64.modulus_def; linarith)

lemma bits_of_long_double_value_range:
  "bits_of_long_double_value v = Some z \<Longrightarrow>
   0 \<le> z \<and> z \<le> max_unsigned_128"
  using IEEE754Compat.qcp_bits_of_float_bounds[of v]
  by (simp add: bits_of_long_double_value_def bits_of_fp128_def
      qcp_word_length_def max_unsigned_128_def; linarith)

definition fexp32 :: "int \<Rightarrow> int" where
  "fexp32 = qcp_FLT_exp (-149) 24"
definition fexp64 :: "int \<Rightarrow> int" where
  "fexp64 = qcp_FLT_exp (-1074) 53"
definition fexp128 :: "int \<Rightarrow> int" where
  "fexp128 = qcp_FLT_exp (-16494) 113"

definition rounded32 :: "mode \<Rightarrow> real \<Rightarrow> real" where
  "rounded32 = qcp_flt_round (-149) 24"
definition rounded64 :: "mode \<Rightarrow> real \<Rightarrow> real" where
  "rounded64 = qcp_flt_round (-1074) 53"
definition rounded128 :: "mode \<Rightarrow> real \<Rightarrow> real" where
  "rounded128 = qcp_flt_round (-16494) 113"

definition in_float32_range where
  "in_float32_range m r \<longleftrightarrow> abs (rounded32 m r) < 2 powr 128"
definition in_float64_range where
  "in_float64_range m r \<longleftrightarrow> abs (rounded64 m r) < 2 powr 1024"
definition in_float128_range where
  "in_float128_range m r \<longleftrightarrow> abs (rounded128 m r) < 2 powr 16384"

lemma rounded32_generic:
  "qcp_generic_format (-149) 24 (rounded32 m r)"
  unfolding rounded32_def
  by (rule qcp_flt_round_generic) simp

lemma rounded64_generic:
  "qcp_generic_format (-1074) 53 (rounded64 m r)"
  unfolding rounded64_def
  by (rule qcp_flt_round_generic) simp

lemma rounded128_generic:
  "qcp_generic_format (-16494) 113 (rounded128 m r)"
  unfolding rounded128_def
  by (rule qcp_flt_round_generic) simp

definition fp32_of_real :: "real \<Rightarrow> fp32" where
  "fp32_of_real r = qcp_round mode_NE (r < 0) r"
definition fp64_of_real :: "real \<Rightarrow> fp64" where
  "fp64_of_real r = qcp_round mode_NE (r < 0) r"
definition fp128_of_real :: "real \<Rightarrow> fp128" where
  "fp128_of_real r = qcp_round mode_NE (r < 0) r"

definition fp32_of_Z :: "int \<Rightarrow> fp32" where
  "fp32_of_Z z = fp32_of_real (of_int z)"
definition fp64_of_Z :: "int \<Rightarrow> fp64" where
  "fp64_of_Z z = fp64_of_real (of_int z)"
definition fp128_of_Z :: "int \<Rightarrow> fp128" where
  "fp128_of_Z z = fp128_of_real (of_int z)"
definition Z_to_fp32 :: "int \<Rightarrow> fp32" where "Z_to_fp32 = fp32_of_Z"
definition Z_to_fp64 :: "int \<Rightarrow> fp64" where "Z_to_fp64 = fp64_of_Z"
definition Z_to_fp128 :: "int \<Rightarrow> fp128" where "Z_to_fp128 = fp128_of_Z"

definition fp32_to_R :: "fp32 \<Rightarrow> real option" where
  "fp32_to_R = qcp_valof_opt"
definition fp64_to_R :: "fp64 \<Rightarrow> real option" where
  "fp64_to_R = qcp_valof_opt"
definition fp128_to_R :: "fp128 \<Rightarrow> real option" where
  "fp128_to_R = qcp_valof_opt"
definition fp32_to_R_total :: "fp32 \<Rightarrow> real" where
  "fp32_to_R_total = qcp_valof_total"
definition fp64_to_R_total :: "fp64 \<Rightarrow> real" where
  "fp64_to_R_total = qcp_valof_total"
definition fp128_to_R_total :: "fp128 \<Rightarrow> real" where
  "fp128_to_R_total = qcp_valof_total"

definition fp32_zero :: fp32 where "fp32_zero = 0"
definition fp32_neg_zero :: fp32 where "fp32_neg_zero = - 0"
definition fp64_zero :: fp64 where "fp64_zero = 0"
definition fp64_neg_zero :: fp64 where "fp64_neg_zero = - 0"
definition fp128_zero :: fp128 where "fp128_zero = 0"
definition fp128_neg_zero :: fp128 where "fp128_neg_zero = - 0"

definition fp32_pos_infinity :: fp32 where "fp32_pos_infinity = IEEE.plus_infinity"
definition fp32_neg_infinity :: fp32 where "fp32_neg_infinity = IEEE.minus_infinity"
definition fp64_pos_infinity :: fp64 where "fp64_pos_infinity = IEEE.plus_infinity"
definition fp64_neg_infinity :: fp64 where "fp64_neg_infinity = IEEE.minus_infinity"
definition fp128_pos_infinity :: fp128 where "fp128_pos_infinity = IEEE.plus_infinity"
definition fp128_neg_infinity :: fp128 where "fp128_neg_infinity = IEEE.minus_infinity"

lemma infinity_and_extreme_finite_bit_patterns:
  "bits_of_fp32 fp32_pos_infinity = 2139095040"
  "bits_of_fp32 fp32_neg_infinity = 4286578688"
  "bits_of_fp64 fp64_pos_infinity = 9218868437227405312"
  "bits_of_fp64 fp64_neg_infinity = 18442240474082181120"
  "bits_of_fp128 fp128_pos_infinity = 2 ^ 127 - 2 ^ 112"
  "bits_of_fp128 fp128_neg_infinity = 2 ^ 128 - 2 ^ 112"
  by (simp_all add: bits_of_fp32_def bits_of_fp64_def bits_of_fp128_def
      fp32_pos_infinity_def fp32_neg_infinity_def fp64_pos_infinity_def
      fp64_neg_infinity_def fp128_pos_infinity_def fp128_neg_infinity_def)

lemma minimum_positive_subnormal_receipts:
  "bits_of_fp32 (fp32_of_bits 1) = 1"
  "bits_of_fp64 (fp64_of_bits 1) = 1"
  "bits_of_fp128 (fp128_of_bits 1) = 1"
  "IEEE.is_denormal (fp32_of_bits 1)"
  "IEEE.is_denormal (fp64_of_bits 1)"
  "IEEE.is_denormal (fp128_of_bits 1)"
  subgoal by simp
  subgoal by simp
  subgoal by simp
  subgoal by (simp add: fp32_of_bits_def IEEE.is_denormal_def)
  subgoal by (simp add: fp64_of_bits_def IEEE.is_denormal_def)
  subgoal by (simp add: fp128_of_bits_def IEEE.is_denormal_def)
  done

lemma fp_of_real_nearest_even_overflow:
  "fp32_of_real (IEEE.threshold TYPE(fp32)) = fp32_pos_infinity"
  "fp64_of_real (IEEE.threshold TYPE(fp64)) = fp64_pos_infinity"
  "fp128_of_real (IEEE.threshold TYPE(fp128)) = fp128_pos_infinity"
  "fp32_of_real (- IEEE.threshold TYPE(fp32)) = fp32_neg_infinity"
  "fp64_of_real (- IEEE.threshold TYPE(fp64)) = fp64_neg_infinity"
  "fp128_of_real (- IEEE.threshold TYPE(fp128)) = fp128_neg_infinity"
  by (simp_all add: fp32_of_real_def fp64_of_real_def fp128_of_real_def
      fp32_pos_infinity_def fp64_pos_infinity_def fp128_pos_infinity_def
      fp32_neg_infinity_def fp64_neg_infinity_def fp128_neg_infinity_def
      qcp_round_def qcp_round_raw_def IEEE.is_zero_def
      qcp_threshold_positive)

definition FLT_MAX :: fp32 where "FLT_MAX = fp32_of_bits 2139095039"
definition FLT_MIN :: fp32 where "FLT_MIN = fp32_of_bits 8388608"
definition DBL_MAX :: fp64 where "DBL_MAX = fp64_of_bits 9218868437227405311"
definition DBL_MIN :: fp64 where "DBL_MIN = fp64_of_bits 4503599627370496"
text \<open>Source caveat: despite its name, Rocq's LDBL_MAX bit pattern is
  positive infinity, not the greatest finite binary128 value. This mirror
  preserves the source definition; paired boundary diagnostics record the
  consequence. Correcting the Rocq constant is outside this migration.\<close>
definition LDBL_MAX :: fp128 where "LDBL_MAX = fp128_of_bits (2 ^ 127 - 2 ^ 112)"
definition LDBL_MIN :: fp128 where "LDBL_MIN = fp128_of_bits (2 ^ 112)"

text \<open>Regression receipts for exceptional cases used by the public tests.\<close>

lemma fp32_invalid_add_is_canonical_nan:
  "fp32_add fp32_pos_infinity fp32_neg_infinity = fp32_nan"
  by (simp add: fp32_add_def fp32_pos_infinity_def fp32_neg_infinity_def fp32_nan_def)

lemma fp32_zero_div_zero_is_canonical_nan:
  "fp32_div fp32_zero fp32_zero = fp32_nan"
  by (simp add: fp32_div_def fp32_zero_def fp32_nan_def
      qcp_div_def IEEE.is_nan_def IEEE.is_zero_def IEEE.is_infinity_def
      IEEE.emax_def fp32_of_bits_def)

lemma fp64_zero_div_zero_is_canonical_nan:
  "fp64_div fp64_zero fp64_zero = fp64_nan"
  by (simp add: fp64_div_def fp64_zero_def fp64_nan_def
      qcp_div_def IEEE.is_nan_def IEEE.is_zero_def IEEE.is_infinity_def
      IEEE.emax_def fp64_of_bits_def)

end
