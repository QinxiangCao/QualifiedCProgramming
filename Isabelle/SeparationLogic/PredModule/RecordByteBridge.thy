theory RecordByteBridge
  imports "SimpleC_SL.CommonAssertion"
begin

text \<open>ScalarByteBridge internal byte-chain normalization. Every byte has
  the architecture's address-range guard. This is not a padding abstraction:
  public record padding is supplied by UCharArray.undef_full.\<close>

context simple_c_arch_separation_logic
begin

fun union_valid_bytes :: "addr \<Rightarrow> nat \<Rightarrow> 'm Model_L" where
  "union_valid_bytes p 0 = emp"
| "union_valid_bytes p (Suc n) = undef_store_uchar p \<star>\<^sub>p union_valid_bytes (p + 1) n"

lemma union_raw_to_valid_bytes:
  assumes valid: "\<And>i. i < n \<Longrightarrow> isvalidptr_char (p + int i)"
  shows "store_bytes_noninit p n |-- union_valid_bytes p n"
  using valid
proof (induction n arbitrary: p)
  case 0
  then show ?case by (simp add: derivable1_def)
next
  case (Suc n)
  have head: "isvalidptr_char p" using Suc.prems[of 0] by simp
  have tail: "store_bytes_noninit (p + 1) n |-- union_valid_bytes (p + 1) n"
    apply (rule Suc.IH)
    using Suc.prems[of "Suc _"] by (simp add: add.assoc)
  show ?case using head tail
    by (auto simp: derivable1_def sepcon_def undef_store_uchar_def store_byte_noninit_def
      andp_def coq_prop_def)
qed

lemma union_valid_bytes_to_raw:
  "union_valid_bytes p n |-- store_bytes_noninit p n"
  by (induction n arbitrary: p;
      auto simp: derivable1_def sepcon_def undef_store_uchar_def store_byte_noninit_def
        andp_def coq_prop_def)

lemma union_valid_bytes_at:
  "i < n \<Longrightarrow> union_valid_bytes p n |-- \<lceil>isvalidptr_char (p + int i)\<rceil>\<^sub>p"
proof (induction n arbitrary: p i)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases i)
    case 0
    then show ?thesis by (auto simp: derivable1_def sepcon_def undef_store_uchar_def
      andp_def coq_prop_def split: if_splits)
  next
    case (Suc j)
    have tail: "union_valid_bytes (p + 1) n |-- \<lceil>isvalidptr_char (p + 1 + int j)\<rceil>\<^sub>p"
      by (rule Suc.IH; use Suc.prems Suc in simp)
    show ?thesis using tail Suc
      by (auto simp: derivable1_def sepcon_def andp_def coq_prop_def add.assoc split: if_splits)
  qed
qed

lemma union_raw_to_valid_bytes_range:
  "0 \<le> p \<Longrightarrow> p + int n - 1 \<le> addr_max_unsigned \<Longrightarrow>
    store_bytes_noninit p n |-- union_valid_bytes p n"
  apply (rule union_raw_to_valid_bytes)
  unfolding isvalidptr_char_def
  by auto

lemma union_valid_bytes_range:
  assumes positive: "0 < n"
  shows "union_valid_bytes p n |--
    \<lceil>0 \<le> p \<and> p + int n - 1 \<le> addr_max_unsigned\<rceil>\<^sub>p && store_bytes_noninit p n"
proof -
  have first: "union_valid_bytes p n |-- \<lceil>isvalidptr_char p\<rceil>\<^sub>p"
    using union_valid_bytes_at[OF positive, of p] by simp
  have last: "union_valid_bytes p n |-- \<lceil>isvalidptr_char (p + int (n - 1))\<rceil>\<^sub>p"
    by (rule union_valid_bytes_at; use positive in simp)
  show ?thesis using first last union_valid_bytes_to_raw[of p n] positive
    by (auto simp: derivable1_def andp_def coq_prop_def isvalidptr_char_def of_nat_diff
      split: if_splits)
qed

end

context DerivedPredSig_Internal
begin

lemma union_indexed_valid_bytes:
  "indexed_undef_seg (\<lambda>i. undef_store_uchar (x + i)) lo (lo + int n) n =
    union_valid_bytes (x + lo) n"
proof (induction n arbitrary: lo)
  case 0
  then show ?case by (simp add: andp_def coq_prop_def)
next
  case (Suc n)
  have bound: "lo + int (Suc n) = (lo + 1) + int n" by simp
  show ?case by (simp only: indexed_undef_seg.simps bound Suc.IH union_valid_bytes.simps;
    simp add: add.assoc)
qed

lemma union_undef_integer_to_valid_bytes:
  "undef_store_integer n alignment p |-- union_valid_bytes p n"
  using union_raw_to_valid_bytes_range[of p n]
  by (auto simp: derivable1_def undef_store_integer_def valid_object_def
    CArch_Operations.valid_object_def CArch_Operations.valid_addr_range_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_valid_bytes_to_undef_integer:
  assumes positive: "0 < n" and alignment: "aligned a p"
  shows "union_valid_bytes p n |-- undef_store_integer n a p"
  using union_valid_bytes_range[OF positive, of p] alignment
  by (auto simp: derivable1_def undef_store_integer_def valid_object_def aligned_def
    CArch_Operations.valid_object_def CArch_Operations.valid_addr_range_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma union_undef_ptr_to_valid_bytes:
  "undef_store_ptr p |-- union_valid_bytes p arch_ptr_size"
  using union_raw_to_valid_bytes_range[of p arch_ptr_size]
  by (auto simp: derivable1_def undef_store_ptr_def
    SimpleC_Arch_Operations.isvalidptr_def CArch_Operations.valid_object_def
    CArch_Operations.valid_addr_range_def andp_def coq_prop_def
    ptr_size_def addr_max_unsigned_def split: if_splits)

lemma union_valid_bytes_to_undef_ptr:
  assumes alignment: "CArch_Operations.aligned arch_ptr_align p"
  shows "union_valid_bytes p arch_ptr_size |-- undef_store_ptr p"
proof -
  have positive: "0 < arch_ptr_size" using ptr_size_pos
    unfolding ptr_size_Z_def CArch_Operations.ptr_size_Z_def by simp
  show ?thesis using union_valid_bytes_range[OF positive, of p] alignment
    by (auto simp: derivable1_def undef_store_ptr_def
      SimpleC_Arch_Operations.isvalidptr_def CArch_Operations.valid_object_def
      CArch_Operations.valid_addr_range_def andp_def coq_prop_def
      ptr_size_def addr_max_unsigned_def CArch_Operations.aligned_def split: if_splits)
qed

end

end
