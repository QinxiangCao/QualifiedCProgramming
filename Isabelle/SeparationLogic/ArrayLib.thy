theory ArrayLib
  imports "./ArrayLibCore"
begin

text \<open>Rocq mirror: SeparationLogic/ArrayLib.v; source SHA-256 895f719273a28b5a8ab2834c0a31aaa8c58ccc16b8905727a080edd369ee87f0.\<close>

locale ArrayLibSig_Operations_Internal = StoreLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 +
  cnote?: c_layout_operations_Internal sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr "int arch_ptr_size" rvalue_expr_equiv lvalue_expr_equiv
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



locale ArrayLibSig_Operations = StoreLib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  cnote?: c_layout_operations "int arch_ptr_size"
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

sublocale retained?: ArrayLibSig_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

locale ArrayLibSig_Internal = ArrayLibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale ArrayLibSig = ArrayLibCoreSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: ArrayLibSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

locale StoreBoolAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreBoolAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreBoolAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreBoolAsElement
begin

type_synonym A = int

end

context StoreBoolAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreBoolAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_bool (x + lo * (cnote.sizeof_front_end_type FET_bool)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_bool (x + lo * (cnote.sizeof_front_end_type FET_bool))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_bool)"

end

context ArrayLibSig_Internal
begin

interpretation BoolArray_ops: StoreBoolAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreBoolAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  BoolArray_ops.sizeA BoolArray_ops.storeA BoolArray_ops.undefstoreA
proof unfold_locales
  show "(BoolArray_ops.storeA x lo a |-- BoolArray_ops.undefstoreA x lo)" for x lo a
    unfolding BoolArray_ops.storeA_def BoolArray_ops.undefstoreA_def
    by (rule store_bool_undef_store_bool)
next
  show "(BoolArray_ops.storeA (x+n*BoolArray_ops.sizeA) lo a --||-- BoolArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: BoolArray_ops.storeA_def BoolArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(BoolArray_ops.undefstoreA (x+n*BoolArray_ops.sizeA) lo --||-- BoolArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: BoolArray_ops.undefstoreA_def BoolArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(BoolArray_ops.storeA x lo a |-- store_align_n BoolArray_ops.sizeA)" for x lo a
    unfolding BoolArray_ops.storeA_def BoolArray_ops.sizeA_def
    by (simp only: cnote.sizeof_bool; rule store_bool_align)
next
  show "(BoolArray_ops.undefstoreA x lo |-- store_align_n BoolArray_ops.sizeA)" for x lo
    unfolding BoolArray_ops.undefstoreA_def BoolArray_ops.sizeA_def
    by (simp only: cnote.sizeof_bool; rule undef_store_bool_align)
qed

sublocale BoolArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  BoolArray_ops.sizeA BoolArray_ops.storeA BoolArray_ops.undefstoreA
  by unfold_locales

end

locale StoreCharAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreCharAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreCharAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreCharAsElement
begin

type_synonym A = int

end

context StoreCharAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreCharAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_char (x + lo * (cnote.sizeof_front_end_type FET_char)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_char (x + lo * (cnote.sizeof_front_end_type FET_char))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_char)"

end

context ArrayLibSig_Internal
begin

interpretation CharArray_ops: StoreCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreCharAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  CharArray_ops.sizeA CharArray_ops.storeA CharArray_ops.undefstoreA
proof unfold_locales
  show "(CharArray_ops.storeA x lo a |-- CharArray_ops.undefstoreA x lo)" for x lo a
    unfolding CharArray_ops.storeA_def CharArray_ops.undefstoreA_def
    by (rule store_char_undef_store_char)
next
  show "(CharArray_ops.storeA (x+n*CharArray_ops.sizeA) lo a --||-- CharArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: CharArray_ops.storeA_def CharArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(CharArray_ops.undefstoreA (x+n*CharArray_ops.sizeA) lo --||-- CharArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: CharArray_ops.undefstoreA_def CharArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(CharArray_ops.storeA x lo a |-- store_align_n CharArray_ops.sizeA)" for x lo a
    unfolding CharArray_ops.storeA_def CharArray_ops.sizeA_def
    by (simp only: cnote.sizeof_char; rule store_char_align)
next
  show "(CharArray_ops.undefstoreA x lo |-- store_align_n CharArray_ops.sizeA)" for x lo
    unfolding CharArray_ops.undefstoreA_def CharArray_ops.sizeA_def
    by (simp only: cnote.sizeof_char; rule undef_store_char_align)
qed

sublocale CharArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  CharArray_ops.sizeA CharArray_ops.storeA CharArray_ops.undefstoreA
  by unfold_locales

end

locale StoreUCharAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreUCharAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreUCharAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreUCharAsElement
begin

type_synonym A = int

end

context StoreUCharAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreUCharAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_uchar (x + lo * (cnote.sizeof_front_end_type FET_uchar)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_uchar (x + lo * (cnote.sizeof_front_end_type FET_uchar))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_uchar)"

end

context ArrayLibSig_Internal
begin

interpretation UCharArray_ops: StoreUCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreUCharAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UCharArray_ops.sizeA UCharArray_ops.storeA UCharArray_ops.undefstoreA
proof unfold_locales
  show "(UCharArray_ops.storeA x lo a |-- UCharArray_ops.undefstoreA x lo)" for x lo a
    unfolding UCharArray_ops.storeA_def UCharArray_ops.undefstoreA_def
    by (rule store_uchar_undef_store_uchar)
next
  show "(UCharArray_ops.storeA (x+n*UCharArray_ops.sizeA) lo a --||-- UCharArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: UCharArray_ops.storeA_def UCharArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UCharArray_ops.undefstoreA (x+n*UCharArray_ops.sizeA) lo --||-- UCharArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: UCharArray_ops.undefstoreA_def UCharArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UCharArray_ops.storeA x lo a |-- store_align_n UCharArray_ops.sizeA)" for x lo a
    unfolding UCharArray_ops.storeA_def UCharArray_ops.sizeA_def
    by (simp only: cnote.sizeof_uchar; rule store_uchar_align)
next
  show "(UCharArray_ops.undefstoreA x lo |-- store_align_n UCharArray_ops.sizeA)" for x lo
    unfolding UCharArray_ops.undefstoreA_def UCharArray_ops.sizeA_def
    by (simp only: cnote.sizeof_uchar; rule undef_store_uchar_align)
qed

sublocale UCharArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UCharArray_ops.sizeA UCharArray_ops.storeA UCharArray_ops.undefstoreA
  by unfold_locales

end

locale StoreShortAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreShortAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreShortAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreShortAsElement
begin

type_synonym A = int

end

context StoreShortAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreShortAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_short (x + lo * (cnote.sizeof_front_end_type FET_short)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_short (x + lo * (cnote.sizeof_front_end_type FET_short))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_short)"

end

context ArrayLibSig_Internal
begin

interpretation ShortArray_ops: StoreShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreShortAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  ShortArray_ops.sizeA ShortArray_ops.storeA ShortArray_ops.undefstoreA
proof unfold_locales
  show "(ShortArray_ops.storeA x lo a |-- ShortArray_ops.undefstoreA x lo)" for x lo a
    unfolding ShortArray_ops.storeA_def ShortArray_ops.undefstoreA_def
    by (rule store_short_undef_store_short)
next
  show "(ShortArray_ops.storeA (x+n*ShortArray_ops.sizeA) lo a --||-- ShortArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: ShortArray_ops.storeA_def ShortArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(ShortArray_ops.undefstoreA (x+n*ShortArray_ops.sizeA) lo --||-- ShortArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: ShortArray_ops.undefstoreA_def ShortArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(ShortArray_ops.storeA x lo a |-- store_align_n ShortArray_ops.sizeA)" for x lo a
    unfolding ShortArray_ops.storeA_def ShortArray_ops.sizeA_def
    by (simp only: cnote.sizeof_short; rule store_short_align)
next
  show "(ShortArray_ops.undefstoreA x lo |-- store_align_n ShortArray_ops.sizeA)" for x lo
    unfolding ShortArray_ops.undefstoreA_def ShortArray_ops.sizeA_def
    by (simp only: cnote.sizeof_short; rule undef_store_short_align)
qed

sublocale ShortArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  ShortArray_ops.sizeA ShortArray_ops.storeA ShortArray_ops.undefstoreA
  by unfold_locales

end

locale StoreUShortAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreUShortAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreUShortAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreUShortAsElement
begin

type_synonym A = int

end

context StoreUShortAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreUShortAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_ushort (x + lo * (cnote.sizeof_front_end_type FET_ushort)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_ushort (x + lo * (cnote.sizeof_front_end_type FET_ushort))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_ushort)"

end

context ArrayLibSig_Internal
begin

interpretation UShortArray_ops: StoreUShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreUShortAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UShortArray_ops.sizeA UShortArray_ops.storeA UShortArray_ops.undefstoreA
proof unfold_locales
  show "(UShortArray_ops.storeA x lo a |-- UShortArray_ops.undefstoreA x lo)" for x lo a
    unfolding UShortArray_ops.storeA_def UShortArray_ops.undefstoreA_def
    by (rule store_ushort_undef_store_ushort)
next
  show "(UShortArray_ops.storeA (x+n*UShortArray_ops.sizeA) lo a --||-- UShortArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: UShortArray_ops.storeA_def UShortArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UShortArray_ops.undefstoreA (x+n*UShortArray_ops.sizeA) lo --||-- UShortArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: UShortArray_ops.undefstoreA_def UShortArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UShortArray_ops.storeA x lo a |-- store_align_n UShortArray_ops.sizeA)" for x lo a
    unfolding UShortArray_ops.storeA_def UShortArray_ops.sizeA_def
    by (simp only: cnote.sizeof_ushort; rule store_ushort_align)
next
  show "(UShortArray_ops.undefstoreA x lo |-- store_align_n UShortArray_ops.sizeA)" for x lo
    unfolding UShortArray_ops.undefstoreA_def UShortArray_ops.sizeA_def
    by (simp only: cnote.sizeof_ushort; rule undef_store_ushort_align)
qed

sublocale UShortArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UShortArray_ops.sizeA UShortArray_ops.storeA UShortArray_ops.undefstoreA
  by unfold_locales

end

locale StoreIntAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreIntAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreIntAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreIntAsElement
begin

type_synonym A = int

end

context StoreIntAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreIntAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_int (x + lo * (cnote.sizeof_front_end_type FET_int)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_int (x + lo * (cnote.sizeof_front_end_type FET_int))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_int)"

end

context ArrayLibSig_Internal
begin

interpretation IntArray_ops: StoreIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreIntAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  IntArray_ops.sizeA IntArray_ops.storeA IntArray_ops.undefstoreA
proof unfold_locales
  show "(IntArray_ops.storeA x lo a |-- IntArray_ops.undefstoreA x lo)" for x lo a
    unfolding IntArray_ops.storeA_def IntArray_ops.undefstoreA_def
    by (rule store_int_undef_store_int)
next
  show "(IntArray_ops.storeA (x+n*IntArray_ops.sizeA) lo a --||-- IntArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: IntArray_ops.storeA_def IntArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(IntArray_ops.undefstoreA (x+n*IntArray_ops.sizeA) lo --||-- IntArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: IntArray_ops.undefstoreA_def IntArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(IntArray_ops.storeA x lo a |-- store_align_n IntArray_ops.sizeA)" for x lo a
    unfolding IntArray_ops.storeA_def IntArray_ops.sizeA_def
    by (simp only: cnote.sizeof_int; rule store_int_align)
next
  show "(IntArray_ops.undefstoreA x lo |-- store_align_n IntArray_ops.sizeA)" for x lo
    unfolding IntArray_ops.undefstoreA_def IntArray_ops.sizeA_def
    by (simp only: cnote.sizeof_int; rule undef_store_int_align)
qed

sublocale IntArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  IntArray_ops.sizeA IntArray_ops.storeA IntArray_ops.undefstoreA
  by unfold_locales

end

locale StoreUIntAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreUIntAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreUIntAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreUIntAsElement
begin

type_synonym A = int

end

context StoreUIntAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreUIntAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_uint (x + lo * (cnote.sizeof_front_end_type FET_uint)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_uint (x + lo * (cnote.sizeof_front_end_type FET_uint))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_uint)"

end

context ArrayLibSig_Internal
begin

interpretation UIntArray_ops: StoreUIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreUIntAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UIntArray_ops.sizeA UIntArray_ops.storeA UIntArray_ops.undefstoreA
proof unfold_locales
  show "(UIntArray_ops.storeA x lo a |-- UIntArray_ops.undefstoreA x lo)" for x lo a
    unfolding UIntArray_ops.storeA_def UIntArray_ops.undefstoreA_def
    by (rule store_uint_undef_store_uint)
next
  show "(UIntArray_ops.storeA (x+n*UIntArray_ops.sizeA) lo a --||-- UIntArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: UIntArray_ops.storeA_def UIntArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UIntArray_ops.undefstoreA (x+n*UIntArray_ops.sizeA) lo --||-- UIntArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: UIntArray_ops.undefstoreA_def UIntArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UIntArray_ops.storeA x lo a |-- store_align_n UIntArray_ops.sizeA)" for x lo a
    unfolding UIntArray_ops.storeA_def UIntArray_ops.sizeA_def
    by (simp only: cnote.sizeof_uint; rule store_uint_align)
next
  show "(UIntArray_ops.undefstoreA x lo |-- store_align_n UIntArray_ops.sizeA)" for x lo
    unfolding UIntArray_ops.undefstoreA_def UIntArray_ops.sizeA_def
    by (simp only: cnote.sizeof_uint; rule undef_store_uint_align)
qed

sublocale UIntArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UIntArray_ops.sizeA UIntArray_ops.storeA UIntArray_ops.undefstoreA
  by unfold_locales

end

locale StoreInt64AsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreInt64AsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreInt64AsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreInt64AsElement
begin

type_synonym A = int

end

context StoreInt64AsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreInt64AsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_int64 (x + lo * (cnote.sizeof_front_end_type FET_int64)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_int64 (x + lo * (cnote.sizeof_front_end_type FET_int64))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_int64)"

end

context ArrayLibSig_Internal
begin

interpretation Int64Array_ops: StoreInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreInt64AsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  Int64Array_ops.sizeA Int64Array_ops.storeA Int64Array_ops.undefstoreA
proof unfold_locales
  show "(Int64Array_ops.storeA x lo a |-- Int64Array_ops.undefstoreA x lo)" for x lo a
    unfolding Int64Array_ops.storeA_def Int64Array_ops.undefstoreA_def
    by (rule store_int64_undef_store_int64)
next
  show "(Int64Array_ops.storeA (x+n*Int64Array_ops.sizeA) lo a --||-- Int64Array_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: Int64Array_ops.storeA_def Int64Array_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(Int64Array_ops.undefstoreA (x+n*Int64Array_ops.sizeA) lo --||-- Int64Array_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: Int64Array_ops.undefstoreA_def Int64Array_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(Int64Array_ops.storeA x lo a |-- store_align_n Int64Array_ops.sizeA)" for x lo a
    unfolding Int64Array_ops.storeA_def Int64Array_ops.sizeA_def
    by (simp only: cnote.sizeof_int64; rule store_int64_align)
next
  show "(Int64Array_ops.undefstoreA x lo |-- store_align_n Int64Array_ops.sizeA)" for x lo
    unfolding Int64Array_ops.undefstoreA_def Int64Array_ops.sizeA_def
    by (simp only: cnote.sizeof_int64; rule undef_store_int64_align)
qed

sublocale Int64Array: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  Int64Array_ops.sizeA Int64Array_ops.storeA Int64Array_ops.undefstoreA
  by unfold_locales

end

locale StoreUInt64AsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreUInt64AsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreUInt64AsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreUInt64AsElement
begin

type_synonym A = int

end

context StoreUInt64AsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreUInt64AsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_uint64 (x + lo * (cnote.sizeof_front_end_type FET_uint64)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_uint64 (x + lo * (cnote.sizeof_front_end_type FET_uint64))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_uint64)"

end

context ArrayLibSig_Internal
begin

interpretation UInt64Array_ops: StoreUInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreUInt64AsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UInt64Array_ops.sizeA UInt64Array_ops.storeA UInt64Array_ops.undefstoreA
proof unfold_locales
  show "(UInt64Array_ops.storeA x lo a |-- UInt64Array_ops.undefstoreA x lo)" for x lo a
    unfolding UInt64Array_ops.storeA_def UInt64Array_ops.undefstoreA_def
    by (rule store_uint64_undef_store_uint64)
next
  show "(UInt64Array_ops.storeA (x+n*UInt64Array_ops.sizeA) lo a --||-- UInt64Array_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: UInt64Array_ops.storeA_def UInt64Array_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UInt64Array_ops.undefstoreA (x+n*UInt64Array_ops.sizeA) lo --||-- UInt64Array_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: UInt64Array_ops.undefstoreA_def UInt64Array_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UInt64Array_ops.storeA x lo a |-- store_align_n UInt64Array_ops.sizeA)" for x lo a
    unfolding UInt64Array_ops.storeA_def UInt64Array_ops.sizeA_def
    by (simp only: cnote.sizeof_uint64; rule store_uint64_align)
next
  show "(UInt64Array_ops.undefstoreA x lo |-- store_align_n UInt64Array_ops.sizeA)" for x lo
    unfolding UInt64Array_ops.undefstoreA_def UInt64Array_ops.sizeA_def
    by (simp only: cnote.sizeof_uint64; rule undef_store_uint64_align)
qed

sublocale UInt64Array: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UInt64Array_ops.sizeA UInt64Array_ops.storeA UInt64Array_ops.undefstoreA
  by unfold_locales

end

locale StoreInt128AsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreInt128AsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreInt128AsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreInt128AsElement
begin

type_synonym A = int

end

context StoreInt128AsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreInt128AsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_int128 (x + lo * (cnote.sizeof_front_end_type FET_int128)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_int128 (x + lo * (cnote.sizeof_front_end_type FET_int128))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_int128)"

end

context ArrayLibSig_Internal
begin

interpretation Int128Array_ops: StoreInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreInt128AsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  Int128Array_ops.sizeA Int128Array_ops.storeA Int128Array_ops.undefstoreA
proof unfold_locales
  show "(Int128Array_ops.storeA x lo a |-- Int128Array_ops.undefstoreA x lo)" for x lo a
    unfolding Int128Array_ops.storeA_def Int128Array_ops.undefstoreA_def
    by (rule store_int128_undef_store_int128)
next
  show "(Int128Array_ops.storeA (x+n*Int128Array_ops.sizeA) lo a --||-- Int128Array_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: Int128Array_ops.storeA_def Int128Array_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(Int128Array_ops.undefstoreA (x+n*Int128Array_ops.sizeA) lo --||-- Int128Array_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: Int128Array_ops.undefstoreA_def Int128Array_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(Int128Array_ops.storeA x lo a |-- store_align_n Int128Array_ops.sizeA)" for x lo a
    unfolding Int128Array_ops.storeA_def Int128Array_ops.sizeA_def
    by (simp only: cnote.sizeof_int128; rule store_int128_align)
next
  show "(Int128Array_ops.undefstoreA x lo |-- store_align_n Int128Array_ops.sizeA)" for x lo
    unfolding Int128Array_ops.undefstoreA_def Int128Array_ops.sizeA_def
    by (simp only: cnote.sizeof_int128; rule undef_store_int128_align)
qed

sublocale Int128Array: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  Int128Array_ops.sizeA Int128Array_ops.storeA Int128Array_ops.undefstoreA
  by unfold_locales

end

locale StoreUInt128AsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreUInt128AsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreUInt128AsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreUInt128AsElement
begin

type_synonym A = int

end

context StoreUInt128AsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreUInt128AsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_uint128 (x + lo * (cnote.sizeof_front_end_type FET_uint128)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_uint128 (x + lo * (cnote.sizeof_front_end_type FET_uint128))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_uint128)"

end

context ArrayLibSig_Internal
begin

interpretation UInt128Array_ops: StoreUInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreUInt128AsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UInt128Array_ops.sizeA UInt128Array_ops.storeA UInt128Array_ops.undefstoreA
proof unfold_locales
  show "(UInt128Array_ops.storeA x lo a |-- UInt128Array_ops.undefstoreA x lo)" for x lo a
    unfolding UInt128Array_ops.storeA_def UInt128Array_ops.undefstoreA_def
    by (rule store_uint128_undef_store_uint128)
next
  show "(UInt128Array_ops.storeA (x+n*UInt128Array_ops.sizeA) lo a --||-- UInt128Array_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: UInt128Array_ops.storeA_def UInt128Array_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UInt128Array_ops.undefstoreA (x+n*UInt128Array_ops.sizeA) lo --||-- UInt128Array_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: UInt128Array_ops.undefstoreA_def UInt128Array_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(UInt128Array_ops.storeA x lo a |-- store_align_n UInt128Array_ops.sizeA)" for x lo a
    unfolding UInt128Array_ops.storeA_def UInt128Array_ops.sizeA_def
    by (simp only: cnote.sizeof_uint128; rule store_uint128_align)
next
  show "(UInt128Array_ops.undefstoreA x lo |-- store_align_n UInt128Array_ops.sizeA)" for x lo
    unfolding UInt128Array_ops.undefstoreA_def UInt128Array_ops.sizeA_def
    by (simp only: cnote.sizeof_uint128; rule undef_store_uint128_align)
qed

sublocale UInt128Array: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  UInt128Array_ops.sizeA UInt128Array_ops.storeA UInt128Array_ops.undefstoreA
  by unfold_locales

end

locale StorePtrAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StorePtrAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StorePtrAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StorePtrAsElement
begin

type_synonym A = int

end

context StorePtrAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StorePtrAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_ptr (x + lo * ptr_size_Z) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_ptr (x + lo * ptr_size_Z)"

definition sizeA :: int where "sizeA = ptr_size_Z"

end

context ArrayLibSig_Internal
begin

interpretation PtrArray_ops: StorePtrAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StorePtrAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  PtrArray_ops.sizeA PtrArray_ops.storeA PtrArray_ops.undefstoreA
proof unfold_locales
  show "(PtrArray_ops.storeA x lo a |-- PtrArray_ops.undefstoreA x lo)" for x lo a
    unfolding PtrArray_ops.storeA_def PtrArray_ops.undefstoreA_def
    by (rule store_ptr_undef_store_ptr)
next
  show "(PtrArray_ops.storeA (x+n*PtrArray_ops.sizeA) lo a --||-- PtrArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: PtrArray_ops.storeA_def PtrArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(PtrArray_ops.undefstoreA (x+n*PtrArray_ops.sizeA) lo --||-- PtrArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: PtrArray_ops.undefstoreA_def PtrArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(PtrArray_ops.storeA x lo a |-- store_align_n PtrArray_ops.sizeA)" for x lo a
    unfolding PtrArray_ops.storeA_def PtrArray_ops.sizeA_def
    by (rule store_ptr_align)
next
  show "(PtrArray_ops.undefstoreA x lo |-- store_align_n PtrArray_ops.sizeA)" for x lo
    unfolding PtrArray_ops.undefstoreA_def PtrArray_ops.sizeA_def
    by (rule undef_store_ptr_align)
qed

sublocale PtrArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  PtrArray_ops.sizeA PtrArray_ops.storeA PtrArray_ops.undefstoreA
  by unfold_locales

end

locale StoreFloatAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreFloatAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreFloatAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreFloatAsElement
begin

type_synonym A = fp32

end

context StoreFloatAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreFloatAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_float (x + lo * (cnote.sizeof_front_end_type FET_float)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_float (x + lo * (cnote.sizeof_front_end_type FET_float))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_float)"

end

context ArrayLibSig_Internal
begin

interpretation FloatArray_ops: StoreFloatAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreFloatAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  FloatArray_ops.sizeA FloatArray_ops.storeA FloatArray_ops.undefstoreA
proof unfold_locales
  show "(FloatArray_ops.storeA x lo a |-- FloatArray_ops.undefstoreA x lo)" for x lo a
    unfolding FloatArray_ops.storeA_def FloatArray_ops.undefstoreA_def
    by (rule store_float_undef_store_float)
next
  show "(FloatArray_ops.storeA (x+n*FloatArray_ops.sizeA) lo a --||-- FloatArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: FloatArray_ops.storeA_def FloatArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(FloatArray_ops.undefstoreA (x+n*FloatArray_ops.sizeA) lo --||-- FloatArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: FloatArray_ops.undefstoreA_def FloatArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(FloatArray_ops.storeA x lo a |-- store_align_n FloatArray_ops.sizeA)" for x lo a
    unfolding FloatArray_ops.storeA_def FloatArray_ops.sizeA_def
    by (simp only: cnote.sizeof_float; rule store_float_align)
next
  show "(FloatArray_ops.undefstoreA x lo |-- store_align_n FloatArray_ops.sizeA)" for x lo
    unfolding FloatArray_ops.undefstoreA_def FloatArray_ops.sizeA_def
    by (simp only: cnote.sizeof_float; rule undef_store_float_align)
qed

sublocale FloatArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  FloatArray_ops.sizeA FloatArray_ops.storeA FloatArray_ops.undefstoreA
  by unfold_locales

end

locale StoreDoubleAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreDoubleAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreDoubleAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreDoubleAsElement
begin

type_synonym A = fp64

end

context StoreDoubleAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreDoubleAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_double (x + lo * (cnote.sizeof_front_end_type FET_double)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_double (x + lo * (cnote.sizeof_front_end_type FET_double))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_double)"

end

context ArrayLibSig_Internal
begin

interpretation DoubleArray_ops: StoreDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreDoubleAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  DoubleArray_ops.sizeA DoubleArray_ops.storeA DoubleArray_ops.undefstoreA
proof unfold_locales
  show "(DoubleArray_ops.storeA x lo a |-- DoubleArray_ops.undefstoreA x lo)" for x lo a
    unfolding DoubleArray_ops.storeA_def DoubleArray_ops.undefstoreA_def
    by (rule store_double_undef_store_double)
next
  show "(DoubleArray_ops.storeA (x+n*DoubleArray_ops.sizeA) lo a --||-- DoubleArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: DoubleArray_ops.storeA_def DoubleArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(DoubleArray_ops.undefstoreA (x+n*DoubleArray_ops.sizeA) lo --||-- DoubleArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: DoubleArray_ops.undefstoreA_def DoubleArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(DoubleArray_ops.storeA x lo a |-- store_align_n DoubleArray_ops.sizeA)" for x lo a
    unfolding DoubleArray_ops.storeA_def DoubleArray_ops.sizeA_def
    by (simp only: cnote.sizeof_double; rule store_double_align)
next
  show "(DoubleArray_ops.undefstoreA x lo |-- store_align_n DoubleArray_ops.sizeA)" for x lo
    unfolding DoubleArray_ops.undefstoreA_def DoubleArray_ops.sizeA_def
    by (simp only: cnote.sizeof_double; rule undef_store_double_align)
qed

sublocale DoubleArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  DoubleArray_ops.sizeA DoubleArray_ops.storeA DoubleArray_ops.undefstoreA
  by unfold_locales

end

locale StoreLongDoubleAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreLongDoubleAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreLongDoubleAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreLongDoubleAsElement
begin

type_synonym A = fp128

end

context StoreLongDoubleAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreLongDoubleAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_long_double (x + lo * (cnote.sizeof_front_end_type FET_long_double)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_long_double (x + lo * (cnote.sizeof_front_end_type FET_long_double))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_long_double)"

end

context ArrayLibSig_Internal
begin

interpretation LongDoubleArray_ops: StoreLongDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreLongDoubleAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  LongDoubleArray_ops.sizeA LongDoubleArray_ops.storeA LongDoubleArray_ops.undefstoreA
proof unfold_locales
  show "(LongDoubleArray_ops.storeA x lo a |-- LongDoubleArray_ops.undefstoreA x lo)" for x lo a
    unfolding LongDoubleArray_ops.storeA_def LongDoubleArray_ops.undefstoreA_def
    by (rule store_long_double_undef_store_long_double)
next
  show "(LongDoubleArray_ops.storeA (x+n*LongDoubleArray_ops.sizeA) lo a --||-- LongDoubleArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: LongDoubleArray_ops.storeA_def LongDoubleArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(LongDoubleArray_ops.undefstoreA (x+n*LongDoubleArray_ops.sizeA) lo --||-- LongDoubleArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: LongDoubleArray_ops.undefstoreA_def LongDoubleArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(LongDoubleArray_ops.storeA x lo a |-- store_align_n LongDoubleArray_ops.sizeA)" for x lo a
    unfolding LongDoubleArray_ops.storeA_def LongDoubleArray_ops.sizeA_def
    by (simp only: cnote.sizeof_long_double; rule store_long_double_align)
next
  show "(LongDoubleArray_ops.undefstoreA x lo |-- store_align_n LongDoubleArray_ops.sizeA)" for x lo
    unfolding LongDoubleArray_ops.undefstoreA_def LongDoubleArray_ops.sizeA_def
    by (simp only: cnote.sizeof_long_double; rule undef_store_long_double_align)
qed

sublocale LongDoubleArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  LongDoubleArray_ops.sizeA LongDoubleArray_ops.storeA LongDoubleArray_ops.undefstoreA
  by unfold_locales

end

locale StoreFiniteFloatAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreFiniteFloatAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreFiniteFloatAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreFiniteFloatAsElement
begin

type_synonym A = fp32

end

context StoreFiniteFloatAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreFiniteFloatAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_finite_float (x + lo * (cnote.sizeof_front_end_type FET_float)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_finite_float (x + lo * (cnote.sizeof_front_end_type FET_float))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_float)"

end

context ArrayLibSig_Internal
begin

interpretation FiniteFloatArray_ops: StoreFiniteFloatAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreFiniteFloatAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  FiniteFloatArray_ops.sizeA FiniteFloatArray_ops.storeA FiniteFloatArray_ops.undefstoreA
proof unfold_locales
  show "(FiniteFloatArray_ops.storeA x lo a |-- FiniteFloatArray_ops.undefstoreA x lo)" for x lo a
    unfolding FiniteFloatArray_ops.storeA_def FiniteFloatArray_ops.undefstoreA_def
    by (rule store_finite_float_undef_store_finite_float)
next
  show "(FiniteFloatArray_ops.storeA (x+n*FiniteFloatArray_ops.sizeA) lo a --||-- FiniteFloatArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: FiniteFloatArray_ops.storeA_def FiniteFloatArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(FiniteFloatArray_ops.undefstoreA (x+n*FiniteFloatArray_ops.sizeA) lo --||-- FiniteFloatArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: FiniteFloatArray_ops.undefstoreA_def FiniteFloatArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(FiniteFloatArray_ops.storeA x lo a |-- store_align_n FiniteFloatArray_ops.sizeA)" for x lo a
    unfolding FiniteFloatArray_ops.storeA_def FiniteFloatArray_ops.sizeA_def
    by (simp only: cnote.sizeof_float; rule store_finite_float_align)
next
  show "(FiniteFloatArray_ops.undefstoreA x lo |-- store_align_n FiniteFloatArray_ops.sizeA)" for x lo
    unfolding FiniteFloatArray_ops.undefstoreA_def FiniteFloatArray_ops.sizeA_def undef_store_finite_float_def
    by (simp only: cnote.sizeof_float; rule undef_store_float_align)
qed

sublocale FiniteFloatArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  FiniteFloatArray_ops.sizeA FiniteFloatArray_ops.storeA FiniteFloatArray_ops.undefstoreA
  by unfold_locales

end

locale StoreFiniteDoubleAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreFiniteDoubleAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreFiniteDoubleAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreFiniteDoubleAsElement
begin

type_synonym A = fp64

end

context StoreFiniteDoubleAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreFiniteDoubleAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_finite_double (x + lo * (cnote.sizeof_front_end_type FET_double)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_finite_double (x + lo * (cnote.sizeof_front_end_type FET_double))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_double)"

end

context ArrayLibSig_Internal
begin

interpretation FiniteDoubleArray_ops: StoreFiniteDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreFiniteDoubleAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  FiniteDoubleArray_ops.sizeA FiniteDoubleArray_ops.storeA FiniteDoubleArray_ops.undefstoreA
proof unfold_locales
  show "(FiniteDoubleArray_ops.storeA x lo a |-- FiniteDoubleArray_ops.undefstoreA x lo)" for x lo a
    unfolding FiniteDoubleArray_ops.storeA_def FiniteDoubleArray_ops.undefstoreA_def
    by (rule store_finite_double_undef_store_finite_double)
next
  show "(FiniteDoubleArray_ops.storeA (x+n*FiniteDoubleArray_ops.sizeA) lo a --||-- FiniteDoubleArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: FiniteDoubleArray_ops.storeA_def FiniteDoubleArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(FiniteDoubleArray_ops.undefstoreA (x+n*FiniteDoubleArray_ops.sizeA) lo --||-- FiniteDoubleArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: FiniteDoubleArray_ops.undefstoreA_def FiniteDoubleArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(FiniteDoubleArray_ops.storeA x lo a |-- store_align_n FiniteDoubleArray_ops.sizeA)" for x lo a
    unfolding FiniteDoubleArray_ops.storeA_def FiniteDoubleArray_ops.sizeA_def
    by (simp only: cnote.sizeof_double; rule store_finite_double_align)
next
  show "(FiniteDoubleArray_ops.undefstoreA x lo |-- store_align_n FiniteDoubleArray_ops.sizeA)" for x lo
    unfolding FiniteDoubleArray_ops.undefstoreA_def FiniteDoubleArray_ops.sizeA_def undef_store_finite_double_def
    by (simp only: cnote.sizeof_double; rule undef_store_double_align)
qed

sublocale FiniteDoubleArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  FiniteDoubleArray_ops.sizeA FiniteDoubleArray_ops.storeA FiniteDoubleArray_ops.undefstoreA
  by unfold_locales

end

locale StoreFiniteLongDoubleAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StoreFiniteLongDoubleAsElement = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StoreFiniteLongDoubleAsElement_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context StoreFiniteLongDoubleAsElement
begin

type_synonym A = fp128

end

context StoreFiniteLongDoubleAsElement_Internal
begin

definition storeA :: "addr \<Rightarrow> int \<Rightarrow> StoreFiniteLongDoubleAsElement.A \<Rightarrow> 'm Model_L" where
  "storeA x lo a = store_finite_long_double (x + lo * (cnote.sizeof_front_end_type FET_long_double)) a"

definition undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undefstoreA x lo = undef_store_finite_long_double (x + lo * (cnote.sizeof_front_end_type FET_long_double))"

definition sizeA :: int where "sizeA = (cnote.sizeof_front_end_type FET_long_double)"

end

context ArrayLibSig_Internal
begin

interpretation FiniteLongDoubleArray_ops: StoreFiniteLongDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale StoreFiniteLongDoubleAsElement_Internal: ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  FiniteLongDoubleArray_ops.sizeA FiniteLongDoubleArray_ops.storeA FiniteLongDoubleArray_ops.undefstoreA
proof unfold_locales
  show "(FiniteLongDoubleArray_ops.storeA x lo a |-- FiniteLongDoubleArray_ops.undefstoreA x lo)" for x lo a
    unfolding FiniteLongDoubleArray_ops.storeA_def FiniteLongDoubleArray_ops.undefstoreA_def
    by (rule store_finite_long_double_undef_store_finite_long_double)
next
  show "(FiniteLongDoubleArray_ops.storeA (x+n*FiniteLongDoubleArray_ops.sizeA) lo a --||-- FiniteLongDoubleArray_ops.storeA x (lo+n) a)" for x n lo a
    by (simp add: FiniteLongDoubleArray_ops.storeA_def FiniteLongDoubleArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(FiniteLongDoubleArray_ops.undefstoreA (x+n*FiniteLongDoubleArray_ops.sizeA) lo --||-- FiniteLongDoubleArray_ops.undefstoreA x (lo+n))" for x n lo
    by (simp add: FiniteLongDoubleArray_ops.undefstoreA_def FiniteLongDoubleArray_ops.sizeA_def algebra_simps logic_equiv_def derivable1_def)
next
  show "(FiniteLongDoubleArray_ops.storeA x lo a |-- store_align_n FiniteLongDoubleArray_ops.sizeA)" for x lo a
    unfolding FiniteLongDoubleArray_ops.storeA_def FiniteLongDoubleArray_ops.sizeA_def
    by (simp only: cnote.sizeof_long_double; rule store_finite_long_double_align)
next
  show "(FiniteLongDoubleArray_ops.undefstoreA x lo |-- store_align_n FiniteLongDoubleArray_ops.sizeA)" for x lo
    unfolding FiniteLongDoubleArray_ops.undefstoreA_def FiniteLongDoubleArray_ops.sizeA_def undef_store_finite_long_double_def
    by (simp only: cnote.sizeof_long_double; rule undef_store_long_double_align)
qed

sublocale FiniteLongDoubleArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  FiniteLongDoubleArray_ops.sizeA FiniteLongDoubleArray_ops.storeA FiniteLongDoubleArray_ops.undefstoreA
  by unfold_locales

end

end
