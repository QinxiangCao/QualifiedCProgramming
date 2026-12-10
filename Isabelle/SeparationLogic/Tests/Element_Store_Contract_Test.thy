theory Element_Store_Contract_Test
  imports "SimpleC_SL.ArrayLibCore"
begin

text \<open>The source element-store signature permits arbitrary sizes.
  An empty storage predicate satisfies its five laws even at zero or negative
  size; positivity must not be added to the generic signature.\<close>

context ArrayLibCoreSig_Internal
begin

context
  fixes element_size :: int
begin

interpretation empty_element: ELEMENT_STORE_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
  endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes
  endian_merge_short endian_merge_int endian_merge_int64
  sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type
  eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  element_size "\<lambda>_ _ (_::unit). {}" "\<lambda>_ _. {}"
  by unfold_locales (simp_all add: derivable1_def logic_equiv_def)

lemma empty_store_arbitrary_size:
  "ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned
    join is_unit mstore mstore_noninit
    endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes
    endian_merge_short endian_merge_int endian_merge_int64
    sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type
    eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
    element_size (\<lambda>_ _ (_::unit). {}) (\<lambda>_ _. {})"
  by (rule empty_element.ELEMENT_STORE_Internal_axioms)

end

lemmas empty_store_zero = empty_store_arbitrary_size[where element_size=0]
lemmas empty_store_negative = empty_store_arbitrary_size[where element_size="-1"]

end

end
