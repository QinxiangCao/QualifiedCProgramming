theory RecordArrayByteBridge
  imports "SimpleC_SL.ArrayLib" RecordByteBridge
begin

context ArrayLibSig_Internal
begin

fun union_uchar_chunks :: "addr \<Rightarrow> int list \<Rightarrow> 'm Model_L" where
  "union_uchar_chunks p [] = emp"
| "union_uchar_chunks p (n # ns) = UCharArray.undef_full p n \<star>\<^sub>p union_uchar_chunks (p + n) ns"

fun union_uchar_chunks_size :: "int list \<Rightarrow> int" where
  "union_uchar_chunks_size [] = 0"
| "union_uchar_chunks_size (n # ns) = n + union_uchar_chunks_size ns"

lemma union_uchar_chunks_size_nonnegative:
  "(\<forall>n \<in> set ns. 0 \<le> n) \<Longrightarrow> 0 \<le> union_uchar_chunks_size ns"
  by (induction ns; auto)

lemma union_uchar_chunks_to_full:
  "(\<forall>n \<in> set ns. 0 \<le> n) \<Longrightarrow>
    union_uchar_chunks p ns |-- UCharArray.undef_full p (union_uchar_chunks_size ns)"
proof (induction ns arbitrary: p)
  case Nil
  then show ?case using UCharArray.undef_full_empty[of p]
    by (simp add: logic_equiv_def)
next
  case (Cons n ns)
  have tail: "union_uchar_chunks (p + n) ns |-- UCharArray.undef_full (p + n) (union_uchar_chunks_size ns)"
    by (rule Cons.IH; use Cons.prems in auto)
  have framed: "UCharArray.undef_full p n \<star>\<^sub>p union_uchar_chunks (p + n) ns |--
    UCharArray.undef_full p n \<star>\<^sub>p UCharArray.undef_full (p + n) (union_uchar_chunks_size ns)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
  have merge: "UCharArray.undef_full p n \<star>\<^sub>p UCharArray.undef_full (p + n) (union_uchar_chunks_size ns) |--
    UCharArray.undef_full p (n + union_uchar_chunks_size ns)"
    using UCharArray.undef_full_merge_to_undef_full[of n "n + union_uchar_chunks_size ns" p]
      Cons.prems union_uchar_chunks_size_nonnegative[of ns]
    by (simp add: StoreUCharAsElement_Internal.sizeA_def)
  show ?case using derivable1_trans[OF framed merge] by simp
qed

lemma union_uchar_full_to_chunks:
  "(\<forall>n \<in> set ns. 0 \<le> n) \<Longrightarrow>
    UCharArray.undef_full p (union_uchar_chunks_size ns) |-- union_uchar_chunks p ns"
proof (induction ns arbitrary: p)
  case Nil
  then show ?case using UCharArray.undef_full_empty[of p]
    by (simp add: logic_equiv_def)
next
  case (Cons n ns)
  have tail: "UCharArray.undef_full (p + n) (union_uchar_chunks_size ns) |-- union_uchar_chunks (p + n) ns"
    by (rule Cons.IH; use Cons.prems in auto)
  have framed: "UCharArray.undef_full p n \<star>\<^sub>p UCharArray.undef_full (p + n) (union_uchar_chunks_size ns) |--
    UCharArray.undef_full p n \<star>\<^sub>p union_uchar_chunks (p + n) ns"
    by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
  have split: "UCharArray.undef_full p (n + union_uchar_chunks_size ns) |--
    UCharArray.undef_full p n \<star>\<^sub>p UCharArray.undef_full (p + n) (union_uchar_chunks_size ns)"
    using UCharArray.undef_full_split_to_undef_full[of n "n + union_uchar_chunks_size ns" p]
      Cons.prems union_uchar_chunks_size_nonnegative[of ns]
    by (simp add: StoreUCharAsElement_Internal.sizeA_def)
  show ?case using derivable1_trans[OF split framed] by simp
qed

lemma union_uchar_full_valid_bytes:
  "UCharArray.undef_full p (int n) = union_valid_bytes p n"
  unfolding UCharArray.undef_full_def indexed_undef_full_def
    StoreUCharAsElement_Internal.sizeA_def StoreUCharAsElement_Internal.undef_cell_def
  using union_indexed_valid_bytes[of p 0 n] by simp

lemma union_undef_integer_to_uchar_full:
  "undef_store_integer n alignment p |-- UCharArray.undef_full p (int n)"
  unfolding union_uchar_full_valid_bytes
  by (rule union_undef_integer_to_valid_bytes)

lemma union_uchar_full_to_undef_integer:
  "0 < n \<Longrightarrow> aligned alignment p \<Longrightarrow>
    UCharArray.undef_full p (int n) |-- undef_store_integer n alignment p"
  unfolding union_uchar_full_valid_bytes
  by (rule union_valid_bytes_to_undef_integer)

lemma union_undef_ptr_to_uchar_full:
  "undef_store_ptr p |-- UCharArray.undef_full p (int arch_ptr_size)"
  unfolding union_uchar_full_valid_bytes
  by (rule union_undef_ptr_to_valid_bytes)

lemma union_uchar_full_to_undef_ptr:
  "CArch_Operations.aligned arch_ptr_align p \<Longrightarrow>
    UCharArray.undef_full p (int arch_ptr_size) |-- undef_store_ptr p"
  unfolding union_uchar_full_valid_bytes
  by (rule union_valid_bytes_to_undef_ptr)

lemma union_undef_char_to_uchar_full:
  "undef_store_char p |-- UCharArray.undef_full p 1"
  by (simp add: union_uchar_full_valid_bytes[of p 1, simplified] undef_store_char_def
    undef_store_uchar_def union_valid_bytes.simps storeaux_sep_emp derivable1_def)

lemma union_uchar_full_to_undef_char:
  "UCharArray.undef_full p 1 |-- undef_store_char p"
  by (simp add: union_uchar_full_valid_bytes[of p 1, simplified] undef_store_char_def
    undef_store_uchar_def union_valid_bytes.simps storeaux_sep_emp derivable1_def)

lemma union_undef_int64_to_uchar_full:
  "undef_store_int64 p |-- UCharArray.undef_full p 8"
  using union_raw_to_valid_bytes_range[of p 8]
  by (auto simp: union_uchar_full_valid_bytes[of p 8, simplified] derivable1_def
    undef_store_int64_def storeaux_noninit8_equation isvalidptr_int64_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_int64:
  "aligned 8 p \<Longrightarrow> UCharArray.undef_full p 8 |-- undef_store_int64 p"
  using union_valid_bytes_range[of 8 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 8, simplified] derivable1_def
    undef_store_int64_def storeaux_noninit8_equation isvalidptr_int64_def aligned_def
    CArch_Operations.aligned_def aligned_4_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

text \<open>The source convenience theorem above requests alignment eight.
  The scalar's real representation needs only four, including 32-bit ABIs.
  Generated record proofs may use this weaker derived premise.\<close>

lemma union_uchar_full_to_undef_int64_aligned4:
  "aligned 4 p \<Longrightarrow> UCharArray.undef_full p 8 |-- undef_store_int64 p"
  using union_valid_bytes_range[of 8 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 8, simplified] derivable1_def
    undef_store_int64_def storeaux_noninit8_equation isvalidptr_int64_def aligned_def
    CArch_Operations.aligned_def aligned_4_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits)


lemma union_undef_short_to_uchar_full:
  "undef_store_short p |-- UCharArray.undef_full p 2"
  using union_raw_to_valid_bytes_range[of p 2]
  by (auto simp: union_uchar_full_valid_bytes[of p 2, simplified] derivable1_def
    undef_store_short_def storeaux_noninit2_equation isvalidptr_short_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_short:
  "aligned 2 p \<Longrightarrow> UCharArray.undef_full p 2 |-- undef_store_short p"
  using union_valid_bytes_range[of 2 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 2, simplified] derivable1_def
    undef_store_short_def storeaux_noninit2_equation isvalidptr_short_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_ushort_to_uchar_full:
  "undef_store_ushort p |-- UCharArray.undef_full p 2"
  using union_raw_to_valid_bytes_range[of p 2]
  by (auto simp: union_uchar_full_valid_bytes[of p 2, simplified] derivable1_def
    undef_store_ushort_def storeaux_noninit2_equation isvalidptr_short_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_ushort:
  "aligned 2 p \<Longrightarrow> UCharArray.undef_full p 2 |-- undef_store_ushort p"
  using union_valid_bytes_range[of 2 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 2, simplified] derivable1_def
    undef_store_ushort_def storeaux_noninit2_equation isvalidptr_short_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_int_to_uchar_full:
  "undef_store_int p |-- UCharArray.undef_full p 4"
  using union_raw_to_valid_bytes_range[of p 4]
  by (auto simp: union_uchar_full_valid_bytes[of p 4, simplified] derivable1_def
    undef_store_int_def storeaux_noninit4_equation isvalidptr_int_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_int:
  "aligned 4 p \<Longrightarrow> UCharArray.undef_full p 4 |-- undef_store_int p"
  using union_valid_bytes_range[of 4 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 4, simplified] derivable1_def
    undef_store_int_def storeaux_noninit4_equation isvalidptr_int_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_uint_to_uchar_full:
  "undef_store_uint p |-- UCharArray.undef_full p 4"
  using union_raw_to_valid_bytes_range[of p 4]
  by (auto simp: union_uchar_full_valid_bytes[of p 4, simplified] derivable1_def
    undef_store_uint_def storeaux_noninit4_equation isvalidptr_int_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_uint:
  "aligned 4 p \<Longrightarrow> UCharArray.undef_full p 4 |-- undef_store_uint p"
  using union_valid_bytes_range[of 4 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 4, simplified] derivable1_def
    undef_store_uint_def storeaux_noninit4_equation isvalidptr_int_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_uint64_to_uchar_full:
  "undef_store_uint64 p |-- UCharArray.undef_full p 8"
  using union_raw_to_valid_bytes_range[of p 8]
  by (auto simp: union_uchar_full_valid_bytes[of p 8, simplified] derivable1_def
    undef_store_uint64_def storeaux_noninit8_equation isvalidptr_int64_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_uint64:
  "aligned 8 p \<Longrightarrow> UCharArray.undef_full p 8 |-- undef_store_uint64 p"
  using union_valid_bytes_range[of 8 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 8, simplified] derivable1_def
    undef_store_uint64_def storeaux_noninit8_equation isvalidptr_int64_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_int128_to_uchar_full:
  "undef_store_int128 p |-- UCharArray.undef_full p 16"
  using union_raw_to_valid_bytes_range[of p 16]
  by (auto simp: union_uchar_full_valid_bytes[of p 16, simplified] derivable1_def
    undef_store_int128_def store_16byte_noninit_def isvalidptr_int128_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_int128:
  "aligned 16 p \<Longrightarrow> UCharArray.undef_full p 16 |-- undef_store_int128 p"
  using union_valid_bytes_range[of 16 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 16, simplified] derivable1_def
    undef_store_int128_def store_16byte_noninit_def isvalidptr_int128_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_uint128_to_uchar_full:
  "undef_store_uint128 p |-- UCharArray.undef_full p 16"
  using union_raw_to_valid_bytes_range[of p 16]
  by (auto simp: union_uchar_full_valid_bytes[of p 16, simplified] derivable1_def
    undef_store_uint128_def store_16byte_noninit_def isvalidptr_int128_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_uint128:
  "aligned 16 p \<Longrightarrow> UCharArray.undef_full p 16 |-- undef_store_uint128 p"
  using union_valid_bytes_range[of 16 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 16, simplified] derivable1_def
    undef_store_uint128_def store_16byte_noninit_def isvalidptr_int128_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_float_to_uchar_full:
  "undef_store_float p |-- UCharArray.undef_full p 4"
  using union_raw_to_valid_bytes_range[of p 4]
  by (auto simp: union_uchar_full_valid_bytes[of p 4, simplified] derivable1_def
    undef_store_float_def storeaux_noninit4_equation isvalidptr_float_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_float:
  "aligned 4 p \<Longrightarrow> UCharArray.undef_full p 4 |-- undef_store_float p"
  using union_valid_bytes_range[of 4 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 4, simplified] derivable1_def
    undef_store_float_def storeaux_noninit4_equation isvalidptr_float_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_double_to_uchar_full:
  "undef_store_double p |-- UCharArray.undef_full p 8"
  using union_raw_to_valid_bytes_range[of p 8]
  by (auto simp: union_uchar_full_valid_bytes[of p 8, simplified] derivable1_def
    undef_store_double_def storeaux_noninit8_equation isvalidptr_double_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_double:
  "aligned 8 p \<Longrightarrow> UCharArray.undef_full p 8 |-- undef_store_double p"
  using union_valid_bytes_range[of 8 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 8, simplified] derivable1_def
    undef_store_double_def storeaux_noninit8_equation isvalidptr_double_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_long_double_to_uchar_full:
  "undef_store_long_double p |-- UCharArray.undef_full p 16"
  using union_raw_to_valid_bytes_range[of p 16]
  by (auto simp: union_uchar_full_valid_bytes[of p 16, simplified] derivable1_def
    undef_store_long_double_def store_16byte_noninit_def isvalidptr_long_double_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_uchar_full_to_undef_long_double:
  "aligned 16 p \<Longrightarrow> UCharArray.undef_full p 16 |-- undef_store_long_double p"
  using union_valid_bytes_range[of 16 p]
  by (auto simp: union_uchar_full_valid_bytes[of p 16, simplified] derivable1_def
    undef_store_long_double_def store_16byte_noninit_def isvalidptr_long_double_def aligned_def
    CArch_Operations.aligned_def aligned_2_def aligned_4_def aligned_8_def andp_def coq_prop_def
    addr_max_unsigned_def split: if_splits; presburger)

lemma union_undef_uchar_to_uchar_full:
  "undef_store_uchar p |-- UCharArray.undef_full p 1"
  using union_undef_char_to_uchar_full[of p]
  by (simp add: undef_store_uchar_def undef_store_char_def)

lemma union_uchar_full_to_undef_uchar:
  "UCharArray.undef_full p 1 |-- undef_store_uchar p"
  using union_uchar_full_to_undef_char[of p]
  by (simp add: undef_store_uchar_def undef_store_char_def)

lemma union_undef_bool_to_uchar_full:
  "undef_store_bool p |-- UCharArray.undef_full p 1"
  using union_undef_char_to_uchar_full[of p]
  by (simp add: undef_store_bool_def undef_store_char_def)

lemma union_uchar_full_to_undef_bool:
  "UCharArray.undef_full p 1 |-- undef_store_bool p"
  using union_uchar_full_to_undef_char[of p]
  by (simp add: undef_store_bool_def undef_store_char_def)


end

end
