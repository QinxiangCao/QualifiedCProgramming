theory Array3LibCore
  imports "./Array2Lib"
begin

text \<open>Rocq mirror: SeparationLogic/Array3LibCore.v.\<close>

locale Array3LibCoreSig_Internal = Array2LibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"



locale Array3LibCoreSig = Array2LibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
begin

sublocale retained?: Array3LibCoreSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

locale Array3Lib_Operations_Internal = Element_Store_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale PlaneArray: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
  by unfold_locales

end

locale Array3Lib_Operations = Element_Store_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale retained?: Array3Lib_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" sizeA storeA undefstoreA
  by unfold_locales

end



locale Array3Lib_Internal = Array3LibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA +
  Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale PlaneArray: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales

end

locale Array3Lib = Array3LibCoreSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  ELEMENT_STORE arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA +
  Array3Lib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale retained?: Array3Lib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales

end



context Array3Lib_Operations_Internal
begin

definition plane_addr :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> addr" where
  "plane_addr x m k i = x + i*m*k*sizeA"

definition plane_store ::
  "int \<Rightarrow> int \<Rightarrow> addr \<Rightarrow> int \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "plane_store m k x i plane = PlaneArray.full (plane_addr x m k i) m k plane"

definition mixed_plane_store ::
  "int \<Rightarrow> int \<Rightarrow> addr \<Rightarrow> int \<Rightarrow>
    'a option list list \<Rightarrow> 'm Model_L" where
  "mixed_plane_store m k x i plane =
    PlaneArray.mixed_full (plane_addr x m k i) m k plane"

definition undef_plane_store ::
  "int \<Rightarrow> int \<Rightarrow> addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_plane_store m k x i = PlaneArray.undef_full (plane_addr x m k i) m k"

definition full ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a list list list \<Rightarrow> 'm Model_L" where
  "full x n m k planes = store_array (plane_store m k) x n planes"

definition missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
    'a list list list \<Rightarrow> 'm Model_L" where
  "missing_i x i lo hi m k planes =
    store_array_missing_i_rec (plane_store m k) x i lo hi planes"

definition mixed_full ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
    'a option list list list \<Rightarrow> 'm Model_L" where
  "mixed_full x n m k planes = store_array (mixed_plane_store m k) x n planes"

definition mixed_missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
    'a option list list list \<Rightarrow> 'm Model_L" where
  "mixed_missing_i x i lo hi m k planes =
    store_array_missing_i_rec (mixed_plane_store m k) x i lo hi planes"

definition undef_full :: "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_full x n m k = store_undef_array (undef_plane_store m k) x n"

definition undef_missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_missing_i x i lo hi m k =
    store_undef_array_missing_i_rec (undef_plane_store m k) x i lo hi (nat (hi-lo))"

end

context Array3Lib_Internal
begin

lemma full_Zlength:
  "full x n m k planes |-- \<lceil>Zlength planes=n\<rceil>\<^sub>p"
  unfolding full_def by (rule store_array_Zlength)

lemma mixed_full_Zlength:
  "mixed_full x n m k planes |-- \<lceil>Zlength planes=n\<rceil>\<^sub>p"
  unfolding mixed_full_def by (rule store_array_Zlength)

lemma missing_i_Zlength:
  "missing_i x i lo hi m k planes |-- \<lceil>Zlength planes=hi-lo\<rceil>\<^sub>p"
  unfolding missing_i_def by (rule store_array_missing_i_rec_Zlength)

lemma mixed_missing_i_Zlength:
  "mixed_missing_i x i lo hi m k planes |-- \<lceil>Zlength planes=hi-lo\<rceil>\<^sub>p"
  unfolding mixed_missing_i_def by (rule store_array_missing_i_rec_Zlength)

lemma full_valid: "full x n m k planes |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
  unfolding full_def by (rule store_array_valid)

lemma mixed_full_valid: "mixed_full x n m k planes |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
  unfolding mixed_full_def by (rule store_array_valid)

lemma plane_store_to_undef_plane_store:
  "plane_store m k x i plane |-- undef_plane_store m k x i"
  unfolding plane_store_def undef_plane_store_def
  by (rule PlaneArray.full_to_undef_full)

lemma mixed_plane_store_to_undef_plane_store:
  "mixed_plane_store m k x i plane |-- undef_plane_store m k x i"
  unfolding mixed_plane_store_def undef_plane_store_def
  by (rule PlaneArray.mixed_full_to_undef_full)

lemma full_split_to_missing_i:
  assumes "0 \<le> i" "i<n"
  shows "full x n m k planes |--
    PlaneArray.full (plane_addr x m k i) m k (Znth i planes []) \<star>\<^sub>p
      missing_i x i 0 n m k planes"
  unfolding full_def plane_store_def missing_i_def
  by (rule store_array_split_to_missing_i_aux[OF assms])

lemma missing_i_merge_to_full:
  assumes "0 \<le> i" "i<n"
  shows "PlaneArray.full (plane_addr x m k i) m k plane \<star>\<^sub>p
      missing_i x i 0 n m k planes |--
    full x n m k (replace_Znth i plane planes)"
  unfolding full_def plane_store_def missing_i_def
  by (rule store_array_missing_i_merge_to_array_aux[OF assms])

lemma mixed_full_split_to_mixed_missing_i:
  assumes "0 \<le> i" "i<n"
  shows "mixed_full x n m k planes |--
    PlaneArray.mixed_full (plane_addr x m k i) m k (Znth i planes []) \<star>\<^sub>p
      mixed_missing_i x i 0 n m k planes"
  unfolding mixed_full_def mixed_plane_store_def mixed_missing_i_def
  by (rule store_array_split_to_missing_i_aux[OF assms])

lemma mixed_missing_i_merge_to_mixed_full:
  assumes "0 \<le> i" "i<n"
  shows "PlaneArray.mixed_full (plane_addr x m k i) m k plane \<star>\<^sub>p
      mixed_missing_i x i 0 n m k planes |--
    mixed_full x n m k (replace_Znth i plane planes)"
  unfolding mixed_full_def mixed_plane_store_def mixed_missing_i_def
  by (rule store_array_missing_i_merge_to_array_aux[OF assms])

lemma undef_full_split_to_undef_missing_i:
  assumes "0 \<le> i" "i<n"
  shows "undef_full x n m k |--
    PlaneArray.undef_full (plane_addr x m k i) m k \<star>\<^sub>p
      undef_missing_i x i 0 n m k"
  unfolding undef_full_def undef_plane_store_def undef_missing_i_def
  using store_undef_array_split_to_missing_i
    [OF assms, of "undef_plane_store m k" x, unfolded undef_plane_store_def]
  by simp

lemma full_to_undef_full: "full x n m k planes |-- undef_full x n m k"
  unfolding full_def undef_full_def
  by (rule store_array_to_undef_array,
      rule plane_store_to_undef_plane_store)

lemma mixed_full_to_undef_full:
  "mixed_full x n m k planes |-- undef_full x n m k"
  unfolding mixed_full_def undef_full_def
  by (rule store_array_to_undef_array,
      rule mixed_plane_store_to_undef_plane_store)

lemma undef_full_valid: "undef_full x n m k |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
proof (unfold undef_full_def store_undef_array_def derivable1_def coq_prop_def,
    intro allI impI)
  fix w
  assume source:
    "w \<in> store_undef_array_rec (undef_plane_store m k) x 0 n (nat n)"
  show "w \<in> {w. 0 \<le> n}"
  proof (cases "0 \<le> n")
    case True
    then show ?thesis by simp
  next
    case False
    have nat_zero: "nat n=0" using False by simp
    have neq: "0 \<noteq> n" using False by linarith
    have contradiction: False
      using source neq
      unfolding nat_zero store_undef_array_rec.simps andp_def coq_prop_def
      by simp
    then show ?thesis by (rule FalseE)
  qed
qed

end

end
