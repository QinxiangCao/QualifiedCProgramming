theory Array3Lib imports "./Array3LibCore" begin

text \<open>Rocq mirror: SeparationLogic/Array3Lib.v; SHA-256 4c472d7769e5d7db8c5193b30048abe30d5b0264b77a13e94b9c7ef1d6566340.\<close>

locale Array3LibSig_Internal = Array3LibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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

interpretation BoolArray3_ops: StoreBoolAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale BoolArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  BoolArray3_ops.sizeA BoolArray3_ops.cell BoolArray3_ops.undef_cell
  rewrites "BoolArray3_ops.sizeA = 1"
    and "BoolArray3_ops.cell = store_bool"
    and "BoolArray3_ops.undef_cell = undef_store_bool"
  by unfold_locales (simp_all add: BoolArray3_ops.sizeA_def BoolArray3_ops.cell_def BoolArray3_ops.undef_cell_def)

interpretation CharArray3_ops: StoreCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale CharArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  CharArray3_ops.sizeA CharArray3_ops.cell CharArray3_ops.undef_cell
  rewrites "CharArray3_ops.sizeA = 1"
    and "CharArray3_ops.cell = store_char"
    and "CharArray3_ops.undef_cell = undef_store_char"
  by unfold_locales (simp_all add: CharArray3_ops.sizeA_def CharArray3_ops.cell_def CharArray3_ops.undef_cell_def)

interpretation UCharArray3_ops: StoreUCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UCharArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UCharArray3_ops.sizeA UCharArray3_ops.cell UCharArray3_ops.undef_cell
  rewrites "UCharArray3_ops.sizeA = 1"
    and "UCharArray3_ops.cell = store_uchar"
    and "UCharArray3_ops.undef_cell = undef_store_uchar"
  by unfold_locales (simp_all add: UCharArray3_ops.sizeA_def UCharArray3_ops.cell_def UCharArray3_ops.undef_cell_def)

interpretation ShortArray3_ops: StoreShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale ShortArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  ShortArray3_ops.sizeA ShortArray3_ops.cell ShortArray3_ops.undef_cell
  rewrites "ShortArray3_ops.sizeA = 2"
    and "ShortArray3_ops.cell = store_short"
    and "ShortArray3_ops.undef_cell = undef_store_short"
  by unfold_locales (simp_all add: ShortArray3_ops.sizeA_def ShortArray3_ops.cell_def ShortArray3_ops.undef_cell_def)

interpretation UShortArray3_ops: StoreUShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UShortArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UShortArray3_ops.sizeA UShortArray3_ops.cell UShortArray3_ops.undef_cell
  rewrites "UShortArray3_ops.sizeA = 2"
    and "UShortArray3_ops.cell = store_ushort"
    and "UShortArray3_ops.undef_cell = undef_store_ushort"
  by unfold_locales (simp_all add: UShortArray3_ops.sizeA_def UShortArray3_ops.cell_def UShortArray3_ops.undef_cell_def)

interpretation IntArray3_ops: StoreIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale IntArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  IntArray3_ops.sizeA IntArray3_ops.cell IntArray3_ops.undef_cell
  rewrites "IntArray3_ops.sizeA = 4"
    and "IntArray3_ops.cell = store_int"
    and "IntArray3_ops.undef_cell = undef_store_int"
  by unfold_locales (simp_all add: IntArray3_ops.sizeA_def IntArray3_ops.cell_def IntArray3_ops.undef_cell_def)

interpretation UIntArray3_ops: StoreUIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UIntArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UIntArray3_ops.sizeA UIntArray3_ops.cell UIntArray3_ops.undef_cell
  rewrites "UIntArray3_ops.sizeA = 4"
    and "UIntArray3_ops.cell = store_uint"
    and "UIntArray3_ops.undef_cell = undef_store_uint"
  by unfold_locales (simp_all add: UIntArray3_ops.sizeA_def UIntArray3_ops.cell_def UIntArray3_ops.undef_cell_def)

interpretation Int64Array3_ops: StoreInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale Int64Array3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  Int64Array3_ops.sizeA Int64Array3_ops.cell Int64Array3_ops.undef_cell
  rewrites "Int64Array3_ops.sizeA = 8"
    and "Int64Array3_ops.cell = store_int64"
    and "Int64Array3_ops.undef_cell = undef_store_int64"
  by unfold_locales (simp_all add: Int64Array3_ops.sizeA_def Int64Array3_ops.cell_def Int64Array3_ops.undef_cell_def)

interpretation UInt64Array3_ops: StoreUInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UInt64Array3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UInt64Array3_ops.sizeA UInt64Array3_ops.cell UInt64Array3_ops.undef_cell
  rewrites "UInt64Array3_ops.sizeA = 8"
    and "UInt64Array3_ops.cell = store_uint64"
    and "UInt64Array3_ops.undef_cell = undef_store_uint64"
  by unfold_locales (simp_all add: UInt64Array3_ops.sizeA_def UInt64Array3_ops.cell_def UInt64Array3_ops.undef_cell_def)

interpretation Int128Array3_ops: StoreInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale Int128Array3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  Int128Array3_ops.sizeA Int128Array3_ops.cell Int128Array3_ops.undef_cell
  rewrites "Int128Array3_ops.sizeA = 16"
    and "Int128Array3_ops.cell = store_int128"
    and "Int128Array3_ops.undef_cell = undef_store_int128"
  by unfold_locales (simp_all add: Int128Array3_ops.sizeA_def Int128Array3_ops.cell_def Int128Array3_ops.undef_cell_def)

interpretation UInt128Array3_ops: StoreUInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UInt128Array3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UInt128Array3_ops.sizeA UInt128Array3_ops.cell UInt128Array3_ops.undef_cell
  rewrites "UInt128Array3_ops.sizeA = 16"
    and "UInt128Array3_ops.cell = store_uint128"
    and "UInt128Array3_ops.undef_cell = undef_store_uint128"
  by unfold_locales (simp_all add: UInt128Array3_ops.sizeA_def UInt128Array3_ops.cell_def UInt128Array3_ops.undef_cell_def)

interpretation FloatArray3_ops: StoreFloatAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale FloatArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FloatArray3_ops.sizeA FloatArray3_ops.cell FloatArray3_ops.undef_cell
  rewrites "FloatArray3_ops.sizeA = 4"
    and "FloatArray3_ops.cell = store_float"
    and "FloatArray3_ops.undef_cell = undef_store_float"
  by unfold_locales (simp_all add: FloatArray3_ops.sizeA_def FloatArray3_ops.cell_def FloatArray3_ops.undef_cell_def)

interpretation DoubleArray3_ops: StoreDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale DoubleArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  DoubleArray3_ops.sizeA DoubleArray3_ops.cell DoubleArray3_ops.undef_cell
  rewrites "DoubleArray3_ops.sizeA = 8"
    and "DoubleArray3_ops.cell = store_double"
    and "DoubleArray3_ops.undef_cell = undef_store_double"
  by unfold_locales (simp_all add: DoubleArray3_ops.sizeA_def DoubleArray3_ops.cell_def DoubleArray3_ops.undef_cell_def)

interpretation LongDoubleArray3_ops: StoreLongDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale LongDoubleArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  LongDoubleArray3_ops.sizeA LongDoubleArray3_ops.cell LongDoubleArray3_ops.undef_cell
  rewrites "LongDoubleArray3_ops.sizeA = 16"
    and "LongDoubleArray3_ops.cell = store_long_double"
    and "LongDoubleArray3_ops.undef_cell = undef_store_long_double"
  by unfold_locales (simp_all add: LongDoubleArray3_ops.sizeA_def LongDoubleArray3_ops.cell_def LongDoubleArray3_ops.undef_cell_def)

interpretation FiniteFloatArray3_ops: StoreFiniteFloatAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale FiniteFloatArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteFloatArray3_ops.sizeA FiniteFloatArray3_ops.cell FiniteFloatArray3_ops.undef_cell
  rewrites "FiniteFloatArray3_ops.sizeA = 4"
    and "FiniteFloatArray3_ops.cell = store_finite_float"
    and "FiniteFloatArray3_ops.undef_cell = undef_store_finite_float"
  by unfold_locales (simp_all add: FiniteFloatArray3_ops.sizeA_def FiniteFloatArray3_ops.cell_def FiniteFloatArray3_ops.undef_cell_def)

interpretation FiniteDoubleArray3_ops: StoreFiniteDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale FiniteDoubleArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteDoubleArray3_ops.sizeA FiniteDoubleArray3_ops.cell FiniteDoubleArray3_ops.undef_cell
  rewrites "FiniteDoubleArray3_ops.sizeA = 8"
    and "FiniteDoubleArray3_ops.cell = store_finite_double"
    and "FiniteDoubleArray3_ops.undef_cell = undef_store_finite_double"
  by unfold_locales (simp_all add: FiniteDoubleArray3_ops.sizeA_def FiniteDoubleArray3_ops.cell_def FiniteDoubleArray3_ops.undef_cell_def)

interpretation FiniteLongDoubleArray3_ops: StoreFiniteLongDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale FiniteLongDoubleArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteLongDoubleArray3_ops.sizeA FiniteLongDoubleArray3_ops.cell FiniteLongDoubleArray3_ops.undef_cell
  rewrites "FiniteLongDoubleArray3_ops.sizeA = 16"
    and "FiniteLongDoubleArray3_ops.cell = store_finite_long_double"
    and "FiniteLongDoubleArray3_ops.undef_cell = undef_store_finite_long_double"
  by unfold_locales (simp_all add: FiniteLongDoubleArray3_ops.sizeA_def FiniteLongDoubleArray3_ops.cell_def FiniteLongDoubleArray3_ops.undef_cell_def)

interpretation PtrArray3_ops: StorePtrAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale PtrArray3: Array3Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  PtrArray3_ops.sizeA PtrArray3_ops.cell PtrArray3_ops.undef_cell
  rewrites "PtrArray3_ops.sizeA = ptr_size_Z"
    and "PtrArray3_ops.cell = store_ptr"
    and "PtrArray3_ops.undef_cell = undef_store_ptr"
  by unfold_locales (simp_all add: PtrArray3_ops.sizeA_def PtrArray3_ops.cell_def PtrArray3_ops.undef_cell_def)

end

locale Array3LibSig = Array3LibCoreSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: Array3LibSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end



end
