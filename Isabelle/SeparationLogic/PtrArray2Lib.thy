theory PtrArray2Lib imports "./PtrArray2LibCore" begin

text \<open>Rocq mirror: SeparationLogic/PtrArray2Lib.v. Pointer storage is the source PtrArray, not a free dictionary.\<close>

locale PtrArray2LibSig_Internal = PtrArray2LibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 +
  StorePtrAsElement_Internal: StorePtrAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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
begin

interpretation BoolPtrArray2_ops: StoreBoolAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale BoolPtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  BoolPtrArray2_ops.sizeA BoolPtrArray2_ops.cell BoolPtrArray2_ops.undef_cell
  rewrites "BoolPtrArray2_ops.sizeA = 1"
    and "BoolPtrArray2_ops.cell = store_bool"
    and "BoolPtrArray2_ops.undef_cell = undef_store_bool"
  by unfold_locales (simp_all add: BoolPtrArray2_ops.sizeA_def BoolPtrArray2_ops.cell_def BoolPtrArray2_ops.undef_cell_def)

interpretation CharPtrArray2_ops: StoreCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale CharPtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  CharPtrArray2_ops.sizeA CharPtrArray2_ops.cell CharPtrArray2_ops.undef_cell
  rewrites "CharPtrArray2_ops.sizeA = 1"
    and "CharPtrArray2_ops.cell = store_char"
    and "CharPtrArray2_ops.undef_cell = undef_store_char"
  by unfold_locales (simp_all add: CharPtrArray2_ops.sizeA_def CharPtrArray2_ops.cell_def CharPtrArray2_ops.undef_cell_def)

interpretation UCharPtrArray2_ops: StoreUCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UCharPtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UCharPtrArray2_ops.sizeA UCharPtrArray2_ops.cell UCharPtrArray2_ops.undef_cell
  rewrites "UCharPtrArray2_ops.sizeA = 1"
    and "UCharPtrArray2_ops.cell = store_uchar"
    and "UCharPtrArray2_ops.undef_cell = undef_store_uchar"
  by unfold_locales (simp_all add: UCharPtrArray2_ops.sizeA_def UCharPtrArray2_ops.cell_def UCharPtrArray2_ops.undef_cell_def)

interpretation ShortPtrArray2_ops: StoreShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale ShortPtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  ShortPtrArray2_ops.sizeA ShortPtrArray2_ops.cell ShortPtrArray2_ops.undef_cell
  rewrites "ShortPtrArray2_ops.sizeA = 2"
    and "ShortPtrArray2_ops.cell = store_short"
    and "ShortPtrArray2_ops.undef_cell = undef_store_short"
  by unfold_locales (simp_all add: ShortPtrArray2_ops.sizeA_def ShortPtrArray2_ops.cell_def ShortPtrArray2_ops.undef_cell_def)

interpretation UShortPtrArray2_ops: StoreUShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UShortPtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UShortPtrArray2_ops.sizeA UShortPtrArray2_ops.cell UShortPtrArray2_ops.undef_cell
  rewrites "UShortPtrArray2_ops.sizeA = 2"
    and "UShortPtrArray2_ops.cell = store_ushort"
    and "UShortPtrArray2_ops.undef_cell = undef_store_ushort"
  by unfold_locales (simp_all add: UShortPtrArray2_ops.sizeA_def UShortPtrArray2_ops.cell_def UShortPtrArray2_ops.undef_cell_def)

interpretation IntPtrArray2_ops: StoreIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale IntPtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  IntPtrArray2_ops.sizeA IntPtrArray2_ops.cell IntPtrArray2_ops.undef_cell
  rewrites "IntPtrArray2_ops.sizeA = 4"
    and "IntPtrArray2_ops.cell = store_int"
    and "IntPtrArray2_ops.undef_cell = undef_store_int"
  by unfold_locales (simp_all add: IntPtrArray2_ops.sizeA_def IntPtrArray2_ops.cell_def IntPtrArray2_ops.undef_cell_def)

interpretation UIntPtrArray2_ops: StoreUIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UIntPtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UIntPtrArray2_ops.sizeA UIntPtrArray2_ops.cell UIntPtrArray2_ops.undef_cell
  rewrites "UIntPtrArray2_ops.sizeA = 4"
    and "UIntPtrArray2_ops.cell = store_uint"
    and "UIntPtrArray2_ops.undef_cell = undef_store_uint"
  by unfold_locales (simp_all add: UIntPtrArray2_ops.sizeA_def UIntPtrArray2_ops.cell_def UIntPtrArray2_ops.undef_cell_def)

interpretation Int64PtrArray2_ops: StoreInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale Int64PtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  Int64PtrArray2_ops.sizeA Int64PtrArray2_ops.cell Int64PtrArray2_ops.undef_cell
  rewrites "Int64PtrArray2_ops.sizeA = 8"
    and "Int64PtrArray2_ops.cell = store_int64"
    and "Int64PtrArray2_ops.undef_cell = undef_store_int64"
  by unfold_locales (simp_all add: Int64PtrArray2_ops.sizeA_def Int64PtrArray2_ops.cell_def Int64PtrArray2_ops.undef_cell_def)

interpretation UInt64PtrArray2_ops: StoreUInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UInt64PtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UInt64PtrArray2_ops.sizeA UInt64PtrArray2_ops.cell UInt64PtrArray2_ops.undef_cell
  rewrites "UInt64PtrArray2_ops.sizeA = 8"
    and "UInt64PtrArray2_ops.cell = store_uint64"
    and "UInt64PtrArray2_ops.undef_cell = undef_store_uint64"
  by unfold_locales (simp_all add: UInt64PtrArray2_ops.sizeA_def UInt64PtrArray2_ops.cell_def UInt64PtrArray2_ops.undef_cell_def)


sublocale PtrPtrArray2: PtrArray2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  StorePtrAsElement_Internal.sizeA StorePtrAsElement_Internal.cell StorePtrAsElement_Internal.undef_cell
  rewrites "StorePtrAsElement_Internal.sizeA = ptr_size_Z"
    and "StorePtrAsElement_Internal.cell = store_ptr"
    and "StorePtrAsElement_Internal.undef_cell = undef_store_ptr"
  by unfold_locales (simp_all add: StorePtrAsElement_Internal.sizeA_def StorePtrAsElement_Internal.cell_def StorePtrAsElement_Internal.undef_cell_def)

end

locale PtrArray2LibSig = PtrArray2LibCoreSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  StorePtrAsElement: StorePtrAsElement arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: PtrArray2LibSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end



end
