theory ArrayLib
  imports "./ArrayLibCore"
begin

text \<open>Rocq mirror: SeparationLogic/ArrayLib.v; source SHA-256 895f719273a28b5a8ab2834c0a31aaa8c58ccc16b8905727a080edd369ee87f0.\<close>

locale ArrayLibSig_Operations_Internal = StoreLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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



locale ArrayLibSig_Operations = StoreLib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

locale ArrayLibSig_Internal = ArrayLibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 +
  ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

locale StoreBoolAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreBoolAsElement
begin

type_synonym A = int

end

context StoreBoolAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreBoolAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_bool"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_bool"

definition sizeA :: int where "sizeA = 1"

end

context ArrayLibSig_Internal
begin

interpretation BoolArray_ops: StoreBoolAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreBoolAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  BoolArray_ops.sizeA BoolArray_ops.cell BoolArray_ops.undef_cell
proof unfold_locales
  show "(BoolArray_ops.cell x a |-- BoolArray_ops.undef_cell x)" for x a
    unfolding BoolArray_ops.cell_def BoolArray_ops.undef_cell_def
    by (rule store_bool_undef_store_bool)
next
  show "(BoolArray_ops.cell x a |-- store_align_n BoolArray_ops.sizeA)" for x a
    unfolding BoolArray_ops.cell_def BoolArray_ops.sizeA_def
    by (rule store_bool_align)
next
  show "(BoolArray_ops.undef_cell x |-- store_align_n BoolArray_ops.sizeA)" for x
    unfolding BoolArray_ops.undef_cell_def BoolArray_ops.sizeA_def
    by (rule undef_store_bool_align)
qed

sublocale BoolArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  BoolArray_ops.sizeA BoolArray_ops.cell BoolArray_ops.undef_cell
  rewrites "BoolArray_ops.sizeA = 1"
    and "BoolArray_ops.cell = store_bool"
    and "BoolArray_ops.undef_cell = undef_store_bool"
  by unfold_locales (simp_all add: BoolArray_ops.sizeA_def BoolArray_ops.cell_def BoolArray_ops.undef_cell_def)

end

locale StoreCharAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreCharAsElement
begin

type_synonym A = int

end

context StoreCharAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreCharAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_char"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_char"

definition sizeA :: int where "sizeA = 1"

end

context ArrayLibSig_Internal
begin

interpretation CharArray_ops: StoreCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreCharAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  CharArray_ops.sizeA CharArray_ops.cell CharArray_ops.undef_cell
proof unfold_locales
  show "(CharArray_ops.cell x a |-- CharArray_ops.undef_cell x)" for x a
    unfolding CharArray_ops.cell_def CharArray_ops.undef_cell_def
    by (rule store_char_undef_store_char)
next
  show "(CharArray_ops.cell x a |-- store_align_n CharArray_ops.sizeA)" for x a
    unfolding CharArray_ops.cell_def CharArray_ops.sizeA_def
    by (rule store_char_align)
next
  show "(CharArray_ops.undef_cell x |-- store_align_n CharArray_ops.sizeA)" for x
    unfolding CharArray_ops.undef_cell_def CharArray_ops.sizeA_def
    by (rule undef_store_char_align)
qed

sublocale CharArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  CharArray_ops.sizeA CharArray_ops.cell CharArray_ops.undef_cell
  rewrites "CharArray_ops.sizeA = 1"
    and "CharArray_ops.cell = store_char"
    and "CharArray_ops.undef_cell = undef_store_char"
  by unfold_locales (simp_all add: CharArray_ops.sizeA_def CharArray_ops.cell_def CharArray_ops.undef_cell_def)

end

locale StoreUCharAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreUCharAsElement
begin

type_synonym A = int

end

context StoreUCharAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreUCharAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_uchar"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_uchar"

definition sizeA :: int where "sizeA = 1"

end

context ArrayLibSig_Internal
begin

interpretation UCharArray_ops: StoreUCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreUCharAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UCharArray_ops.sizeA UCharArray_ops.cell UCharArray_ops.undef_cell
proof unfold_locales
  show "(UCharArray_ops.cell x a |-- UCharArray_ops.undef_cell x)" for x a
    unfolding UCharArray_ops.cell_def UCharArray_ops.undef_cell_def
    by (rule store_uchar_undef_store_uchar)
next
  show "(UCharArray_ops.cell x a |-- store_align_n UCharArray_ops.sizeA)" for x a
    unfolding UCharArray_ops.cell_def UCharArray_ops.sizeA_def
    by (rule store_uchar_align)
next
  show "(UCharArray_ops.undef_cell x |-- store_align_n UCharArray_ops.sizeA)" for x
    unfolding UCharArray_ops.undef_cell_def UCharArray_ops.sizeA_def
    by (rule undef_store_uchar_align)
qed

sublocale UCharArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UCharArray_ops.sizeA UCharArray_ops.cell UCharArray_ops.undef_cell
  rewrites "UCharArray_ops.sizeA = 1"
    and "UCharArray_ops.cell = store_uchar"
    and "UCharArray_ops.undef_cell = undef_store_uchar"
  by unfold_locales (simp_all add: UCharArray_ops.sizeA_def UCharArray_ops.cell_def UCharArray_ops.undef_cell_def)

end

locale StoreShortAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreShortAsElement
begin

type_synonym A = int

end

context StoreShortAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreShortAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_short"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_short"

definition sizeA :: int where "sizeA = 2"

end

context ArrayLibSig_Internal
begin

interpretation ShortArray_ops: StoreShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreShortAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  ShortArray_ops.sizeA ShortArray_ops.cell ShortArray_ops.undef_cell
proof unfold_locales
  show "(ShortArray_ops.cell x a |-- ShortArray_ops.undef_cell x)" for x a
    unfolding ShortArray_ops.cell_def ShortArray_ops.undef_cell_def
    by (rule store_short_undef_store_short)
next
  show "(ShortArray_ops.cell x a |-- store_align_n ShortArray_ops.sizeA)" for x a
    unfolding ShortArray_ops.cell_def ShortArray_ops.sizeA_def
    by (rule store_short_align)
next
  show "(ShortArray_ops.undef_cell x |-- store_align_n ShortArray_ops.sizeA)" for x
    unfolding ShortArray_ops.undef_cell_def ShortArray_ops.sizeA_def
    by (rule undef_store_short_align)
qed

sublocale ShortArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  ShortArray_ops.sizeA ShortArray_ops.cell ShortArray_ops.undef_cell
  rewrites "ShortArray_ops.sizeA = 2"
    and "ShortArray_ops.cell = store_short"
    and "ShortArray_ops.undef_cell = undef_store_short"
  by unfold_locales (simp_all add: ShortArray_ops.sizeA_def ShortArray_ops.cell_def ShortArray_ops.undef_cell_def)

end

locale StoreUShortAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreUShortAsElement
begin

type_synonym A = int

end

context StoreUShortAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreUShortAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_ushort"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_ushort"

definition sizeA :: int where "sizeA = 2"

end

context ArrayLibSig_Internal
begin

interpretation UShortArray_ops: StoreUShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreUShortAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UShortArray_ops.sizeA UShortArray_ops.cell UShortArray_ops.undef_cell
proof unfold_locales
  show "(UShortArray_ops.cell x a |-- UShortArray_ops.undef_cell x)" for x a
    unfolding UShortArray_ops.cell_def UShortArray_ops.undef_cell_def
    by (rule store_ushort_undef_store_ushort)
next
  show "(UShortArray_ops.cell x a |-- store_align_n UShortArray_ops.sizeA)" for x a
    unfolding UShortArray_ops.cell_def UShortArray_ops.sizeA_def
    by (rule store_ushort_align)
next
  show "(UShortArray_ops.undef_cell x |-- store_align_n UShortArray_ops.sizeA)" for x
    unfolding UShortArray_ops.undef_cell_def UShortArray_ops.sizeA_def
    by (rule undef_store_ushort_align)
qed

sublocale UShortArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UShortArray_ops.sizeA UShortArray_ops.cell UShortArray_ops.undef_cell
  rewrites "UShortArray_ops.sizeA = 2"
    and "UShortArray_ops.cell = store_ushort"
    and "UShortArray_ops.undef_cell = undef_store_ushort"
  by unfold_locales (simp_all add: UShortArray_ops.sizeA_def UShortArray_ops.cell_def UShortArray_ops.undef_cell_def)

end

locale StoreIntAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreIntAsElement
begin

type_synonym A = int

end

context StoreIntAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreIntAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_int"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_int"

definition sizeA :: int where "sizeA = 4"

end

context ArrayLibSig_Internal
begin

interpretation IntArray_ops: StoreIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreIntAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  IntArray_ops.sizeA IntArray_ops.cell IntArray_ops.undef_cell
proof unfold_locales
  show "(IntArray_ops.cell x a |-- IntArray_ops.undef_cell x)" for x a
    unfolding IntArray_ops.cell_def IntArray_ops.undef_cell_def
    by (rule store_int_undef_store_int)
next
  show "(IntArray_ops.cell x a |-- store_align_n IntArray_ops.sizeA)" for x a
    unfolding IntArray_ops.cell_def IntArray_ops.sizeA_def
    by (rule store_int_align)
next
  show "(IntArray_ops.undef_cell x |-- store_align_n IntArray_ops.sizeA)" for x
    unfolding IntArray_ops.undef_cell_def IntArray_ops.sizeA_def
    by (rule undef_store_int_align)
qed

sublocale IntArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  IntArray_ops.sizeA IntArray_ops.cell IntArray_ops.undef_cell
  rewrites "IntArray_ops.sizeA = 4"
    and "IntArray_ops.cell = store_int"
    and "IntArray_ops.undef_cell = undef_store_int"
  by unfold_locales (simp_all add: IntArray_ops.sizeA_def IntArray_ops.cell_def IntArray_ops.undef_cell_def)

end

locale StoreUIntAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreUIntAsElement
begin

type_synonym A = int

end

context StoreUIntAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreUIntAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_uint"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_uint"

definition sizeA :: int where "sizeA = 4"

end

context ArrayLibSig_Internal
begin

interpretation UIntArray_ops: StoreUIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreUIntAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UIntArray_ops.sizeA UIntArray_ops.cell UIntArray_ops.undef_cell
proof unfold_locales
  show "(UIntArray_ops.cell x a |-- UIntArray_ops.undef_cell x)" for x a
    unfolding UIntArray_ops.cell_def UIntArray_ops.undef_cell_def
    by (rule store_uint_undef_store_uint)
next
  show "(UIntArray_ops.cell x a |-- store_align_n UIntArray_ops.sizeA)" for x a
    unfolding UIntArray_ops.cell_def UIntArray_ops.sizeA_def
    by (rule store_uint_align)
next
  show "(UIntArray_ops.undef_cell x |-- store_align_n UIntArray_ops.sizeA)" for x
    unfolding UIntArray_ops.undef_cell_def UIntArray_ops.sizeA_def
    by (rule undef_store_uint_align)
qed

sublocale UIntArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UIntArray_ops.sizeA UIntArray_ops.cell UIntArray_ops.undef_cell
  rewrites "UIntArray_ops.sizeA = 4"
    and "UIntArray_ops.cell = store_uint"
    and "UIntArray_ops.undef_cell = undef_store_uint"
  by unfold_locales (simp_all add: UIntArray_ops.sizeA_def UIntArray_ops.cell_def UIntArray_ops.undef_cell_def)

end

locale StoreInt64AsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreInt64AsElement
begin

type_synonym A = int

end

context StoreInt64AsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreInt64AsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_int64"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_int64"

definition sizeA :: int where "sizeA = 8"

end

context ArrayLibSig_Internal
begin

interpretation Int64Array_ops: StoreInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreInt64AsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  Int64Array_ops.sizeA Int64Array_ops.cell Int64Array_ops.undef_cell
proof unfold_locales
  show "(Int64Array_ops.cell x a |-- Int64Array_ops.undef_cell x)" for x a
    unfolding Int64Array_ops.cell_def Int64Array_ops.undef_cell_def
    by (rule store_int64_undef_store_int64)
next
  show "(Int64Array_ops.cell x a |-- store_align_n Int64Array_ops.sizeA)" for x a
    unfolding Int64Array_ops.cell_def Int64Array_ops.sizeA_def
    by (rule store_int64_align)
next
  show "(Int64Array_ops.undef_cell x |-- store_align_n Int64Array_ops.sizeA)" for x
    unfolding Int64Array_ops.undef_cell_def Int64Array_ops.sizeA_def
    by (rule undef_store_int64_align)
qed

sublocale Int64Array: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  Int64Array_ops.sizeA Int64Array_ops.cell Int64Array_ops.undef_cell
  rewrites "Int64Array_ops.sizeA = 8"
    and "Int64Array_ops.cell = store_int64"
    and "Int64Array_ops.undef_cell = undef_store_int64"
  by unfold_locales (simp_all add: Int64Array_ops.sizeA_def Int64Array_ops.cell_def Int64Array_ops.undef_cell_def)

end

locale StoreUInt64AsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreUInt64AsElement
begin

type_synonym A = int

end

context StoreUInt64AsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreUInt64AsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_uint64"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_uint64"

definition sizeA :: int where "sizeA = 8"

end

context ArrayLibSig_Internal
begin

interpretation UInt64Array_ops: StoreUInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreUInt64AsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UInt64Array_ops.sizeA UInt64Array_ops.cell UInt64Array_ops.undef_cell
proof unfold_locales
  show "(UInt64Array_ops.cell x a |-- UInt64Array_ops.undef_cell x)" for x a
    unfolding UInt64Array_ops.cell_def UInt64Array_ops.undef_cell_def
    by (rule store_uint64_undef_store_uint64)
next
  show "(UInt64Array_ops.cell x a |-- store_align_n UInt64Array_ops.sizeA)" for x a
    unfolding UInt64Array_ops.cell_def UInt64Array_ops.sizeA_def
    by (rule store_uint64_align)
next
  show "(UInt64Array_ops.undef_cell x |-- store_align_n UInt64Array_ops.sizeA)" for x
    unfolding UInt64Array_ops.undef_cell_def UInt64Array_ops.sizeA_def
    by (rule undef_store_uint64_align)
qed

sublocale UInt64Array: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UInt64Array_ops.sizeA UInt64Array_ops.cell UInt64Array_ops.undef_cell
  rewrites "UInt64Array_ops.sizeA = 8"
    and "UInt64Array_ops.cell = store_uint64"
    and "UInt64Array_ops.undef_cell = undef_store_uint64"
  by unfold_locales (simp_all add: UInt64Array_ops.sizeA_def UInt64Array_ops.cell_def UInt64Array_ops.undef_cell_def)

end

locale StoreInt128AsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreInt128AsElement
begin

type_synonym A = int

end

context StoreInt128AsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreInt128AsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_int128"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_int128"

definition sizeA :: int where "sizeA = 16"

end

context ArrayLibSig_Internal
begin

interpretation Int128Array_ops: StoreInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreInt128AsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  Int128Array_ops.sizeA Int128Array_ops.cell Int128Array_ops.undef_cell
proof unfold_locales
  show "(Int128Array_ops.cell x a |-- Int128Array_ops.undef_cell x)" for x a
    unfolding Int128Array_ops.cell_def Int128Array_ops.undef_cell_def
    by (rule store_int128_undef_store_int128)
next
  show "(Int128Array_ops.cell x a |-- store_align_n Int128Array_ops.sizeA)" for x a
    unfolding Int128Array_ops.cell_def Int128Array_ops.sizeA_def
    by (rule store_int128_align)
next
  show "(Int128Array_ops.undef_cell x |-- store_align_n Int128Array_ops.sizeA)" for x
    unfolding Int128Array_ops.undef_cell_def Int128Array_ops.sizeA_def
    by (rule undef_store_int128_align)
qed

sublocale Int128Array: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  Int128Array_ops.sizeA Int128Array_ops.cell Int128Array_ops.undef_cell
  rewrites "Int128Array_ops.sizeA = 16"
    and "Int128Array_ops.cell = store_int128"
    and "Int128Array_ops.undef_cell = undef_store_int128"
  by unfold_locales (simp_all add: Int128Array_ops.sizeA_def Int128Array_ops.cell_def Int128Array_ops.undef_cell_def)

end

locale StoreUInt128AsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreUInt128AsElement
begin

type_synonym A = int

end

context StoreUInt128AsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreUInt128AsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_uint128"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_uint128"

definition sizeA :: int where "sizeA = 16"

end

context ArrayLibSig_Internal
begin

interpretation UInt128Array_ops: StoreUInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreUInt128AsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UInt128Array_ops.sizeA UInt128Array_ops.cell UInt128Array_ops.undef_cell
proof unfold_locales
  show "(UInt128Array_ops.cell x a |-- UInt128Array_ops.undef_cell x)" for x a
    unfolding UInt128Array_ops.cell_def UInt128Array_ops.undef_cell_def
    by (rule store_uint128_undef_store_uint128)
next
  show "(UInt128Array_ops.cell x a |-- store_align_n UInt128Array_ops.sizeA)" for x a
    unfolding UInt128Array_ops.cell_def UInt128Array_ops.sizeA_def
    by (rule store_uint128_align)
next
  show "(UInt128Array_ops.undef_cell x |-- store_align_n UInt128Array_ops.sizeA)" for x
    unfolding UInt128Array_ops.undef_cell_def UInt128Array_ops.sizeA_def
    by (rule undef_store_uint128_align)
qed

sublocale UInt128Array: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UInt128Array_ops.sizeA UInt128Array_ops.cell UInt128Array_ops.undef_cell
  rewrites "UInt128Array_ops.sizeA = 16"
    and "UInt128Array_ops.cell = store_uint128"
    and "UInt128Array_ops.undef_cell = undef_store_uint128"
  by unfold_locales (simp_all add: UInt128Array_ops.sizeA_def UInt128Array_ops.cell_def UInt128Array_ops.undef_cell_def)

end

locale StorePtrAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StorePtrAsElement
begin

type_synonym A = int

end

context StorePtrAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StorePtrAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_ptr"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_ptr"

definition sizeA :: int where "sizeA = ptr_size_Z"

end

context ArrayLibSig_Internal
begin

interpretation PtrArray_ops: StorePtrAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StorePtrAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  PtrArray_ops.sizeA PtrArray_ops.cell PtrArray_ops.undef_cell
proof unfold_locales
  show "(PtrArray_ops.cell x a |-- PtrArray_ops.undef_cell x)" for x a
    unfolding PtrArray_ops.cell_def PtrArray_ops.undef_cell_def
    by (rule store_ptr_undef_store_ptr)
next
  show "(PtrArray_ops.cell x a |-- store_align_n PtrArray_ops.sizeA)" for x a
    unfolding PtrArray_ops.cell_def PtrArray_ops.sizeA_def
    by (rule store_ptr_align)
next
  show "(PtrArray_ops.undef_cell x |-- store_align_n PtrArray_ops.sizeA)" for x
    unfolding PtrArray_ops.undef_cell_def PtrArray_ops.sizeA_def
    by (rule undef_store_ptr_align)
qed

sublocale PtrArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  PtrArray_ops.sizeA PtrArray_ops.cell PtrArray_ops.undef_cell
  rewrites "PtrArray_ops.sizeA = ptr_size_Z"
    and "PtrArray_ops.cell = store_ptr"
    and "PtrArray_ops.undef_cell = undef_store_ptr"
  by unfold_locales (simp_all add: PtrArray_ops.sizeA_def PtrArray_ops.cell_def PtrArray_ops.undef_cell_def)

end

locale StoreFloatAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreFloatAsElement
begin

type_synonym A = fp32

end

context StoreFloatAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreFloatAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_float"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_float"

definition sizeA :: int where "sizeA = 4"

end

context ArrayLibSig_Internal
begin

interpretation FloatArray_ops: StoreFloatAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreFloatAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FloatArray_ops.sizeA FloatArray_ops.cell FloatArray_ops.undef_cell
proof unfold_locales
  show "(FloatArray_ops.cell x a |-- FloatArray_ops.undef_cell x)" for x a
    unfolding FloatArray_ops.cell_def FloatArray_ops.undef_cell_def
    by (rule store_float_undef_store_float)
next
  show "(FloatArray_ops.cell x a |-- store_align_n FloatArray_ops.sizeA)" for x a
    unfolding FloatArray_ops.cell_def FloatArray_ops.sizeA_def
    by (rule store_float_align)
next
  show "(FloatArray_ops.undef_cell x |-- store_align_n FloatArray_ops.sizeA)" for x
    unfolding FloatArray_ops.undef_cell_def FloatArray_ops.sizeA_def
    by (rule undef_store_float_align)
qed

sublocale FloatArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FloatArray_ops.sizeA FloatArray_ops.cell FloatArray_ops.undef_cell
  rewrites "FloatArray_ops.sizeA = 4"
    and "FloatArray_ops.cell = store_float"
    and "FloatArray_ops.undef_cell = undef_store_float"
  by unfold_locales (simp_all add: FloatArray_ops.sizeA_def FloatArray_ops.cell_def FloatArray_ops.undef_cell_def)

end

locale StoreDoubleAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreDoubleAsElement
begin

type_synonym A = fp64

end

context StoreDoubleAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreDoubleAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_double"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_double"

definition sizeA :: int where "sizeA = 8"

end

context ArrayLibSig_Internal
begin

interpretation DoubleArray_ops: StoreDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreDoubleAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  DoubleArray_ops.sizeA DoubleArray_ops.cell DoubleArray_ops.undef_cell
proof unfold_locales
  show "(DoubleArray_ops.cell x a |-- DoubleArray_ops.undef_cell x)" for x a
    unfolding DoubleArray_ops.cell_def DoubleArray_ops.undef_cell_def
    by (rule store_double_undef_store_double)
next
  show "(DoubleArray_ops.cell x a |-- store_align_n DoubleArray_ops.sizeA)" for x a
    unfolding DoubleArray_ops.cell_def DoubleArray_ops.sizeA_def
    by (rule store_double_align)
next
  show "(DoubleArray_ops.undef_cell x |-- store_align_n DoubleArray_ops.sizeA)" for x
    unfolding DoubleArray_ops.undef_cell_def DoubleArray_ops.sizeA_def
    by (rule undef_store_double_align)
qed

sublocale DoubleArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  DoubleArray_ops.sizeA DoubleArray_ops.cell DoubleArray_ops.undef_cell
  rewrites "DoubleArray_ops.sizeA = 8"
    and "DoubleArray_ops.cell = store_double"
    and "DoubleArray_ops.undef_cell = undef_store_double"
  by unfold_locales (simp_all add: DoubleArray_ops.sizeA_def DoubleArray_ops.cell_def DoubleArray_ops.undef_cell_def)

end

locale StoreLongDoubleAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreLongDoubleAsElement
begin

type_synonym A = fp128

end

context StoreLongDoubleAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreLongDoubleAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_long_double"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_long_double"

definition sizeA :: int where "sizeA = 16"

end

context ArrayLibSig_Internal
begin

interpretation LongDoubleArray_ops: StoreLongDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreLongDoubleAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  LongDoubleArray_ops.sizeA LongDoubleArray_ops.cell LongDoubleArray_ops.undef_cell
proof unfold_locales
  show "(LongDoubleArray_ops.cell x a |-- LongDoubleArray_ops.undef_cell x)" for x a
    unfolding LongDoubleArray_ops.cell_def LongDoubleArray_ops.undef_cell_def
    by (rule store_long_double_undef_store_long_double)
next
  show "(LongDoubleArray_ops.cell x a |-- store_align_n LongDoubleArray_ops.sizeA)" for x a
    unfolding LongDoubleArray_ops.cell_def LongDoubleArray_ops.sizeA_def
    by (rule store_long_double_align)
next
  show "(LongDoubleArray_ops.undef_cell x |-- store_align_n LongDoubleArray_ops.sizeA)" for x
    unfolding LongDoubleArray_ops.undef_cell_def LongDoubleArray_ops.sizeA_def
    by (rule undef_store_long_double_align)
qed

sublocale LongDoubleArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  LongDoubleArray_ops.sizeA LongDoubleArray_ops.cell LongDoubleArray_ops.undef_cell
  rewrites "LongDoubleArray_ops.sizeA = 16"
    and "LongDoubleArray_ops.cell = store_long_double"
    and "LongDoubleArray_ops.undef_cell = undef_store_long_double"
  by unfold_locales (simp_all add: LongDoubleArray_ops.sizeA_def LongDoubleArray_ops.cell_def LongDoubleArray_ops.undef_cell_def)

end

locale StoreFiniteFloatAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreFiniteFloatAsElement
begin

type_synonym A = fp32

end

context StoreFiniteFloatAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreFiniteFloatAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_finite_float"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_finite_float"

definition sizeA :: int where "sizeA = 4"

end

context ArrayLibSig_Internal
begin

interpretation FiniteFloatArray_ops: StoreFiniteFloatAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreFiniteFloatAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteFloatArray_ops.sizeA FiniteFloatArray_ops.cell FiniteFloatArray_ops.undef_cell
proof unfold_locales
  show "(FiniteFloatArray_ops.cell x a |-- FiniteFloatArray_ops.undef_cell x)" for x a
    unfolding FiniteFloatArray_ops.cell_def FiniteFloatArray_ops.undef_cell_def
    by (rule store_finite_float_undef_store_finite_float)
next
  show "(FiniteFloatArray_ops.cell x a |-- store_align_n FiniteFloatArray_ops.sizeA)" for x a
    unfolding FiniteFloatArray_ops.cell_def FiniteFloatArray_ops.sizeA_def
    by (rule store_finite_float_align)
next
  show "(FiniteFloatArray_ops.undef_cell x |-- store_align_n FiniteFloatArray_ops.sizeA)" for x
    unfolding FiniteFloatArray_ops.undef_cell_def FiniteFloatArray_ops.sizeA_def undef_store_finite_float_def
    by (rule undef_store_float_align)
qed

sublocale FiniteFloatArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteFloatArray_ops.sizeA FiniteFloatArray_ops.cell FiniteFloatArray_ops.undef_cell
  rewrites "FiniteFloatArray_ops.sizeA = 4"
    and "FiniteFloatArray_ops.cell = store_finite_float"
    and "FiniteFloatArray_ops.undef_cell = undef_store_finite_float"
  by unfold_locales (simp_all add: FiniteFloatArray_ops.sizeA_def FiniteFloatArray_ops.cell_def FiniteFloatArray_ops.undef_cell_def)

end

locale StoreFiniteDoubleAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreFiniteDoubleAsElement
begin

type_synonym A = fp64

end

context StoreFiniteDoubleAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreFiniteDoubleAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_finite_double"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_finite_double"

definition sizeA :: int where "sizeA = 8"

end

context ArrayLibSig_Internal
begin

interpretation FiniteDoubleArray_ops: StoreFiniteDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreFiniteDoubleAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteDoubleArray_ops.sizeA FiniteDoubleArray_ops.cell FiniteDoubleArray_ops.undef_cell
proof unfold_locales
  show "(FiniteDoubleArray_ops.cell x a |-- FiniteDoubleArray_ops.undef_cell x)" for x a
    unfolding FiniteDoubleArray_ops.cell_def FiniteDoubleArray_ops.undef_cell_def
    by (rule store_finite_double_undef_store_finite_double)
next
  show "(FiniteDoubleArray_ops.cell x a |-- store_align_n FiniteDoubleArray_ops.sizeA)" for x a
    unfolding FiniteDoubleArray_ops.cell_def FiniteDoubleArray_ops.sizeA_def
    by (rule store_finite_double_align)
next
  show "(FiniteDoubleArray_ops.undef_cell x |-- store_align_n FiniteDoubleArray_ops.sizeA)" for x
    unfolding FiniteDoubleArray_ops.undef_cell_def FiniteDoubleArray_ops.sizeA_def undef_store_finite_double_def
    by (rule undef_store_double_align)
qed

sublocale FiniteDoubleArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteDoubleArray_ops.sizeA FiniteDoubleArray_ops.cell FiniteDoubleArray_ops.undef_cell
  rewrites "FiniteDoubleArray_ops.sizeA = 8"
    and "FiniteDoubleArray_ops.cell = store_finite_double"
    and "FiniteDoubleArray_ops.undef_cell = undef_store_finite_double"
  by unfold_locales (simp_all add: FiniteDoubleArray_ops.sizeA_def FiniteDoubleArray_ops.cell_def FiniteDoubleArray_ops.undef_cell_def)

end

locale StoreFiniteLongDoubleAsElement_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end

context StoreFiniteLongDoubleAsElement
begin

type_synonym A = fp128

end

context StoreFiniteLongDoubleAsElement_Internal
begin

definition cell :: "addr \<Rightarrow> StoreFiniteLongDoubleAsElement.A \<Rightarrow> 'm Model_L" where
  "cell = store_finite_long_double"

definition undef_cell :: "addr \<Rightarrow> 'm Model_L" where
  "undef_cell = undef_store_finite_long_double"

definition sizeA :: int where "sizeA = 16"

end

context ArrayLibSig_Internal
begin

interpretation FiniteLongDoubleArray_ops: StoreFiniteLongDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale StoreFiniteLongDoubleAsElement_Internal: ELEMENT_CELL_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteLongDoubleArray_ops.sizeA FiniteLongDoubleArray_ops.cell FiniteLongDoubleArray_ops.undef_cell
proof unfold_locales
  show "(FiniteLongDoubleArray_ops.cell x a |-- FiniteLongDoubleArray_ops.undef_cell x)" for x a
    unfolding FiniteLongDoubleArray_ops.cell_def FiniteLongDoubleArray_ops.undef_cell_def
    by (rule store_finite_long_double_undef_store_finite_long_double)
next
  show "(FiniteLongDoubleArray_ops.cell x a |-- store_align_n FiniteLongDoubleArray_ops.sizeA)" for x a
    unfolding FiniteLongDoubleArray_ops.cell_def FiniteLongDoubleArray_ops.sizeA_def
    by (rule store_finite_long_double_align)
next
  show "(FiniteLongDoubleArray_ops.undef_cell x |-- store_align_n FiniteLongDoubleArray_ops.sizeA)" for x
    unfolding FiniteLongDoubleArray_ops.undef_cell_def FiniteLongDoubleArray_ops.sizeA_def undef_store_finite_long_double_def
    by (rule undef_store_long_double_align)
qed

sublocale FiniteLongDoubleArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteLongDoubleArray_ops.sizeA FiniteLongDoubleArray_ops.cell FiniteLongDoubleArray_ops.undef_cell
  rewrites "FiniteLongDoubleArray_ops.sizeA = 16"
    and "FiniteLongDoubleArray_ops.cell = store_finite_long_double"
    and "FiniteLongDoubleArray_ops.undef_cell = undef_store_finite_long_double"
  by unfold_locales (simp_all add: FiniteLongDoubleArray_ops.sizeA_def FiniteLongDoubleArray_ops.cell_def FiniteLongDoubleArray_ops.undef_cell_def)

end

end
