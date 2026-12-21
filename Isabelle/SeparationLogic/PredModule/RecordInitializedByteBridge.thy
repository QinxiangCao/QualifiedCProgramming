theory RecordInitializedByteBridge
  imports RecordByteBridge
begin

text \<open>The source dependent byte vector is represented by a list with
  its length checked. Invalid shapes denote false, as in store_bytes; no
  arbitrary value is selected for a missing vector element.\<close>

context SimpleC_Store_Operations
begin

fun store_bytes_as :: "(addr \<Rightarrow> int \<Rightarrow> 'm Model_L) \<Rightarrow>
    addr \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> 'm Model_L" where
  "store_bytes_as B p 0 bs = (if bs = [] then emp else \<lceil>False\<rceil>\<^sub>p)"
| "store_bytes_as B p (Suc n) [] = \<lceil>False\<rceil>\<^sub>p"
| "store_bytes_as B p (Suc n) (b # bs) = B p b \<star>\<^sub>p store_bytes_as B (p + 1) n bs"

end

context simple_c_arch_separation_logic
begin

lemma store_bytes_as_backward:
  assumes byte: "\<And>p v. B p v |-- store_byte p v"
  shows "store_bytes_as B p n bs |-- store_bytes p n bs"
  using byte
  by (induction n arbitrary: p bs; case_tac bs;
    auto simp: derivable1_def store_byte_def sepcon_def coq_prop_def; blast)

lemma uchar_bytes_to_raw:
  "store_bytes_as store_uchar p n bs |-- store_bytes p n bs"
  by (rule store_bytes_as_backward;
    auto simp: derivable1_def store_uchar_def andp_def coq_prop_def)

lemma uchar_bytes_to_valid:
  "store_bytes_as store_uchar p n bs |-- union_valid_bytes p n"
  using mstore_mstore_noninit
  by (induction n arbitrary: p bs; case_tac bs;
    auto simp: derivable1_def store_byte_def store_uchar_def store_byte_noninit_def
      undef_store_uchar_def andp_def coq_prop_def sepcon_def; blast)

lemma uchar_bytes_valid_range:
  "0 < n \<Longrightarrow> store_bytes_as store_uchar p n bs |--
    \<lceil>CArch_Operations.valid_addr_range addr_max_unsigned p (int n)\<rceil>\<^sub>p"
  using derivable1_trans[OF uchar_bytes_to_valid union_valid_bytes_range, of n p bs]
  by (auto simp: derivable1_def andp_def coq_prop_def CArch_Operations.valid_addr_range_def
    split: if_splits)

end

context DerivedPredSig_Internal
begin

lemma uchar_indexed_seg_bytes:
  "length bs = n \<Longrightarrow>
    indexed_seg (\<lambda>i. store_uchar (x + i)) lo (lo + int n) bs =
      store_bytes_as store_uchar (x + lo) n bs"
proof (induction bs arbitrary: lo n)
  case Nil
  then show ?case by (simp add: andp_def coq_prop_def)
next
  case (Cons b bs)
  then obtain k where n: "n = Suc k" "length bs = k" by (cases n; auto)
  have bound: "lo + int (Suc k) = (lo + 1) + int k" by simp
  show ?case by (simp only: n(1) indexed_seg.simps store_bytes_as.simps bound
    Cons.IH[OF n(2)]; simp add: add.assoc)
qed

lemma uchar_bytes_to_store_integer:
  assumes positive: "0 < n" and shape: "vector_wf n bs"
    and alignment: "aligned a p" and merged: "merge_n_bytes n bs v"
    and value_range: "valid_signed_value n v"
  shows "store_bytes_as store_uchar p n bs |-- store_integer n a p v"
  using uchar_bytes_valid_range[OF positive, of p bs] uchar_bytes_to_raw[of p n bs]
    shape alignment merged value_range
  by (auto simp: derivable1_def store_integer_def store_bytes_Z_def exp_def
    valid_object_def CArch_Operations.valid_object_def aligned_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

lemma uchar_bytes_to_store_uinteger:
  assumes positive: "0 < n" and shape: "vector_wf n bs"
    and alignment: "aligned a p" and merged: "merge_n_bytes n bs v"
    and value_range: "valid_unsigned_value n v"
  shows "store_bytes_as store_uchar p n bs |-- store_uinteger n a p v"
  using uchar_bytes_valid_range[OF positive, of p bs] uchar_bytes_to_raw[of p n bs]
    shape alignment merged value_range
  by (auto simp: derivable1_def store_uinteger_def store_bytes_Z_def exp_def
    valid_object_def CArch_Operations.valid_object_def aligned_def
    andp_def coq_prop_def addr_max_unsigned_def split: if_splits)

end

end
