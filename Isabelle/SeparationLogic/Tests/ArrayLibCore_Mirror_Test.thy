theory ArrayLibCore_Mirror_Test imports ArrayLibCore begin

context ArrayLib_Operations_Internal
begin
lemma mixed_initialized_case:
  "mixedstoreA x i (Some a) = storeA x i a" by simp
lemma mixed_undefined_case:
  "mixedstoreA x i None = undefstoreA x i" by simp
lemma source_segment_equation:
  "seg x lo hi xs = store_array_rec storeA x lo hi xs"
  by (rule seg_def)
lemma empty_full_equation:
  "full x n [] = andp (coq_prop (0=n)) (andp (coq_prop True) emp)"
  by (simp add: full_def store_array_def)
end

context StoreLib_Operations_Internal
begin
interpretation bool_positive: ArrayLib_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
  endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes
  endian_merge_short endian_merge_int endian_merge_int64
  1 "\<lambda>x i (a::bool). coq_prop a" "\<lambda>x i. coq_prop True"
  by unfold_locales
interpretation bool_negative: ArrayLib_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
  endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes
  endian_merge_short endian_merge_int endian_merge_int64
  2 "\<lambda>x i (a::bool). coq_prop (\<not> a)" "\<lambda>x i. coq_prop False"
  by unfold_locales
lemma same_carrier_operation_instances_distinct:
  "bool_positive.mixedstoreA p i (Some True) \<noteq>
    bool_negative.mixedstoreA p i (Some True)"
  by (simp add: ArrayLib_Operations_Internal.mixedstoreA.simps coq_prop_def)
lemma same_carrier_undefined_instances_distinct:
  "bool_positive.mixedstoreA p i None \<noteq> bool_negative.mixedstoreA p i None"
  by (simp add: ArrayLib_Operations_Internal.mixedstoreA.simps coq_prop_def)
end

context ELEMENT_STORE_Internal
begin
interpretation array_view: ArrayLib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
  endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes
  endian_merge_short endian_merge_int endian_merge_int64
  sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type
  eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales
lemma generic_array_functor_alias:
  "derivable1 (array_view.full p n xs) (array_view.undef_full p n)"
  by (rule array_view.full_to_undef_full)
end

context ArrayLib_Internal
begin
lemma source_full_length:
  "derivable1 (full x n xs) (coq_prop (int (length xs)=n))"
  by (rule full_length)
lemma source_missing_replacement:
  "0 \<le> n \<Longrightarrow> n < m \<Longrightarrow>
    derivable1 (sepcon (storeA x n a) (missing_i x n 0 m xs))
      (full x m (replace_Znth n a xs))"
  by (rule missing_i_merge_to_full)
end

ML_file "ArrayCore_Source_Requests.ML"



end
