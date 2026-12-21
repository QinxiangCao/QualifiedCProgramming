theory Array_Scalar_Notation_Test
  imports SimpleC_SL.ArrayLib
begin

text \<open>All scalar views expose exact storage leaves. No test unfolds a cell,
  address alias, or fold, and no tactic implementation is changed.\<close>

context ArrayLibSig_Internal
begin

lemma bool_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "BoolArray.full x n xs \<star>\<^sub>p F |--
    store_bool (x + i * 1) (Znth i xs d) \<star>\<^sub>p BoolArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: BoolArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma bool_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_bool (x + i * 1) a \<star>\<^sub>p BoolArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    BoolArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: BoolArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma char_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "CharArray.full x n xs \<star>\<^sub>p F |--
    store_char (x + i * 1) (Znth i xs d) \<star>\<^sub>p CharArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: CharArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma char_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_char (x + i * 1) a \<star>\<^sub>p CharArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    CharArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: CharArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma uchar_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "UCharArray.full x n xs \<star>\<^sub>p F |--
    store_uchar (x + i * 1) (Znth i xs d) \<star>\<^sub>p UCharArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: UCharArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma uchar_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_uchar (x + i * 1) a \<star>\<^sub>p UCharArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    UCharArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: UCharArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma short_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "ShortArray.full x n xs \<star>\<^sub>p F |--
    store_short (x + i * 2) (Znth i xs d) \<star>\<^sub>p ShortArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: ShortArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma short_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_short (x + i * 2) a \<star>\<^sub>p ShortArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    ShortArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: ShortArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma ushort_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "UShortArray.full x n xs \<star>\<^sub>p F |--
    store_ushort (x + i * 2) (Znth i xs d) \<star>\<^sub>p UShortArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: UShortArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma ushort_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_ushort (x + i * 2) a \<star>\<^sub>p UShortArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    UShortArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: UShortArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma int_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "IntArray.full x n xs \<star>\<^sub>p F |--
    store_int (x + i * 4) (Znth i xs d) \<star>\<^sub>p IntArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: IntArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma int_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_int (x + i * 4) a \<star>\<^sub>p IntArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    IntArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: IntArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma uint_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "UIntArray.full x n xs \<star>\<^sub>p F |--
    store_uint (x + i * 4) (Znth i xs d) \<star>\<^sub>p UIntArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: UIntArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma uint_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_uint (x + i * 4) a \<star>\<^sub>p UIntArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    UIntArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: UIntArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma int64_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "Int64Array.full x n xs \<star>\<^sub>p F |--
    store_int64 (x + i * 8) (Znth i xs d) \<star>\<^sub>p Int64Array.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: Int64Array.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma int64_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_int64 (x + i * 8) a \<star>\<^sub>p Int64Array.missing_i x i 0 n xs \<star>\<^sub>p F |--
    Int64Array.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: Int64Array.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma uint64_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "UInt64Array.full x n xs \<star>\<^sub>p F |--
    store_uint64 (x + i * 8) (Znth i xs d) \<star>\<^sub>p UInt64Array.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: UInt64Array.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma uint64_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_uint64 (x + i * 8) a \<star>\<^sub>p UInt64Array.missing_i x i 0 n xs \<star>\<^sub>p F |--
    UInt64Array.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: UInt64Array.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma int128_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "Int128Array.full x n xs \<star>\<^sub>p F |--
    store_int128 (x + i * 16) (Znth i xs d) \<star>\<^sub>p Int128Array.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: Int128Array.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma int128_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_int128 (x + i * 16) a \<star>\<^sub>p Int128Array.missing_i x i 0 n xs \<star>\<^sub>p F |--
    Int128Array.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: Int128Array.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma uint128_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "UInt128Array.full x n xs \<star>\<^sub>p F |--
    store_uint128 (x + i * 16) (Znth i xs d) \<star>\<^sub>p UInt128Array.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: UInt128Array.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma uint128_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_uint128 (x + i * 16) a \<star>\<^sub>p UInt128Array.missing_i x i 0 n xs \<star>\<^sub>p F |--
    UInt128Array.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: UInt128Array.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma ptr_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "PtrArray.full x n xs \<star>\<^sub>p F |--
    store_ptr (x + i * ptr_size_Z) (Znth i xs d) \<star>\<^sub>p PtrArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: PtrArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma ptr_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_ptr (x + i * ptr_size_Z) a \<star>\<^sub>p PtrArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    PtrArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: PtrArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma float_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "FloatArray.full x n xs \<star>\<^sub>p F |--
    store_float (x + i * 4) (Znth i xs d) \<star>\<^sub>p FloatArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: FloatArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma float_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_float (x + i * 4) a \<star>\<^sub>p FloatArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    FloatArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: FloatArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma double_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "DoubleArray.full x n xs \<star>\<^sub>p F |--
    store_double (x + i * 8) (Znth i xs d) \<star>\<^sub>p DoubleArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: DoubleArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma double_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_double (x + i * 8) a \<star>\<^sub>p DoubleArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    DoubleArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: DoubleArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma long_double_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "LongDoubleArray.full x n xs \<star>\<^sub>p F |--
    store_long_double (x + i * 16) (Znth i xs d) \<star>\<^sub>p LongDoubleArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: LongDoubleArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma long_double_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_long_double (x + i * 16) a \<star>\<^sub>p LongDoubleArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    LongDoubleArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: LongDoubleArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma finite_float_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "FiniteFloatArray.full x n xs \<star>\<^sub>p F |--
    store_finite_float (x + i * 4) (Znth i xs d) \<star>\<^sub>p FiniteFloatArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: FiniteFloatArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma finite_float_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_finite_float (x + i * 4) a \<star>\<^sub>p FiniteFloatArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    FiniteFloatArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: FiniteFloatArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma finite_double_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "FiniteDoubleArray.full x n xs \<star>\<^sub>p F |--
    store_finite_double (x + i * 8) (Znth i xs d) \<star>\<^sub>p FiniteDoubleArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: FiniteDoubleArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma finite_double_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_finite_double (x + i * 8) a \<star>\<^sub>p FiniteDoubleArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    FiniteDoubleArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: FiniteDoubleArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma finite_long_double_framed_split:
  assumes "0 \<le> i" "i < n"
  shows "FiniteLongDoubleArray.full x n xs \<star>\<^sub>p F |--
    store_finite_long_double (x + i * 16) (Znth i xs d) \<star>\<^sub>p FiniteLongDoubleArray.missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: FiniteLongDoubleArray.full_split_to_missing_i[OF assms, of x xs d]; cancel)

lemma finite_long_double_framed_merge:
  assumes "0 \<le> i" "i < n"
  shows "store_finite_long_double (x + i * 16) a \<star>\<^sub>p FiniteLongDoubleArray.missing_i x i 0 n xs \<star>\<^sub>p F |--
    FiniteLongDoubleArray.full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: FiniteLongDoubleArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

end

end

