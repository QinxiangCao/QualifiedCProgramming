theory Array2Lib imports "./Array2LibCore" begin

text \<open>Rocq mirror: SeparationLogic/Array2Lib.v; SHA-256 a8b53ebfc372b6295161f9a2b8c8733b528fac75b66c1bbfb8656ec29fa3cd65.\<close>

locale Array2LibSig_Internal = Array2LibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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

interpretation BoolArray2_ops: StoreBoolAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale BoolArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  BoolArray2_ops.sizeA BoolArray2_ops.cell BoolArray2_ops.undef_cell
  rewrites "BoolArray2_ops.sizeA = 1"
    and "BoolArray2_ops.cell = store_bool"
    and "BoolArray2_ops.undef_cell = undef_store_bool"
  by unfold_locales (simp_all add: BoolArray2_ops.sizeA_def BoolArray2_ops.cell_def BoolArray2_ops.undef_cell_def)

interpretation CharArray2_ops: StoreCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale CharArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  CharArray2_ops.sizeA CharArray2_ops.cell CharArray2_ops.undef_cell
  rewrites "CharArray2_ops.sizeA = 1"
    and "CharArray2_ops.cell = store_char"
    and "CharArray2_ops.undef_cell = undef_store_char"
  by unfold_locales (simp_all add: CharArray2_ops.sizeA_def CharArray2_ops.cell_def CharArray2_ops.undef_cell_def)

interpretation UCharArray2_ops: StoreUCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UCharArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UCharArray2_ops.sizeA UCharArray2_ops.cell UCharArray2_ops.undef_cell
  rewrites "UCharArray2_ops.sizeA = 1"
    and "UCharArray2_ops.cell = store_uchar"
    and "UCharArray2_ops.undef_cell = undef_store_uchar"
  by unfold_locales (simp_all add: UCharArray2_ops.sizeA_def UCharArray2_ops.cell_def UCharArray2_ops.undef_cell_def)

interpretation ShortArray2_ops: StoreShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale ShortArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  ShortArray2_ops.sizeA ShortArray2_ops.cell ShortArray2_ops.undef_cell
  rewrites "ShortArray2_ops.sizeA = 2"
    and "ShortArray2_ops.cell = store_short"
    and "ShortArray2_ops.undef_cell = undef_store_short"
  by unfold_locales (simp_all add: ShortArray2_ops.sizeA_def ShortArray2_ops.cell_def ShortArray2_ops.undef_cell_def)

interpretation UShortArray2_ops: StoreUShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UShortArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UShortArray2_ops.sizeA UShortArray2_ops.cell UShortArray2_ops.undef_cell
  rewrites "UShortArray2_ops.sizeA = 2"
    and "UShortArray2_ops.cell = store_ushort"
    and "UShortArray2_ops.undef_cell = undef_store_ushort"
  by unfold_locales (simp_all add: UShortArray2_ops.sizeA_def UShortArray2_ops.cell_def UShortArray2_ops.undef_cell_def)

interpretation IntArray2_ops: StoreIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale IntArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  IntArray2_ops.sizeA IntArray2_ops.cell IntArray2_ops.undef_cell
  rewrites "IntArray2_ops.sizeA = 4"
    and "IntArray2_ops.cell = store_int"
    and "IntArray2_ops.undef_cell = undef_store_int"
  by unfold_locales (simp_all add: IntArray2_ops.sizeA_def IntArray2_ops.cell_def IntArray2_ops.undef_cell_def)

interpretation UIntArray2_ops: StoreUIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UIntArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UIntArray2_ops.sizeA UIntArray2_ops.cell UIntArray2_ops.undef_cell
  rewrites "UIntArray2_ops.sizeA = 4"
    and "UIntArray2_ops.cell = store_uint"
    and "UIntArray2_ops.undef_cell = undef_store_uint"
  by unfold_locales (simp_all add: UIntArray2_ops.sizeA_def UIntArray2_ops.cell_def UIntArray2_ops.undef_cell_def)

interpretation Int64Array2_ops: StoreInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale Int64Array2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  Int64Array2_ops.sizeA Int64Array2_ops.cell Int64Array2_ops.undef_cell
  rewrites "Int64Array2_ops.sizeA = 8"
    and "Int64Array2_ops.cell = store_int64"
    and "Int64Array2_ops.undef_cell = undef_store_int64"
  by unfold_locales (simp_all add: Int64Array2_ops.sizeA_def Int64Array2_ops.cell_def Int64Array2_ops.undef_cell_def)

interpretation UInt64Array2_ops: StoreUInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UInt64Array2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UInt64Array2_ops.sizeA UInt64Array2_ops.cell UInt64Array2_ops.undef_cell
  rewrites "UInt64Array2_ops.sizeA = 8"
    and "UInt64Array2_ops.cell = store_uint64"
    and "UInt64Array2_ops.undef_cell = undef_store_uint64"
  by unfold_locales (simp_all add: UInt64Array2_ops.sizeA_def UInt64Array2_ops.cell_def UInt64Array2_ops.undef_cell_def)

interpretation Int128Array2_ops: StoreInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale Int128Array2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  Int128Array2_ops.sizeA Int128Array2_ops.cell Int128Array2_ops.undef_cell
  rewrites "Int128Array2_ops.sizeA = 16"
    and "Int128Array2_ops.cell = store_int128"
    and "Int128Array2_ops.undef_cell = undef_store_int128"
  by unfold_locales (simp_all add: Int128Array2_ops.sizeA_def Int128Array2_ops.cell_def Int128Array2_ops.undef_cell_def)

interpretation UInt128Array2_ops: StoreUInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale UInt128Array2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  UInt128Array2_ops.sizeA UInt128Array2_ops.cell UInt128Array2_ops.undef_cell
  rewrites "UInt128Array2_ops.sizeA = 16"
    and "UInt128Array2_ops.cell = store_uint128"
    and "UInt128Array2_ops.undef_cell = undef_store_uint128"
  by unfold_locales (simp_all add: UInt128Array2_ops.sizeA_def UInt128Array2_ops.cell_def UInt128Array2_ops.undef_cell_def)

interpretation FloatArray2_ops: StoreFloatAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale FloatArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FloatArray2_ops.sizeA FloatArray2_ops.cell FloatArray2_ops.undef_cell
  rewrites "FloatArray2_ops.sizeA = 4"
    and "FloatArray2_ops.cell = store_float"
    and "FloatArray2_ops.undef_cell = undef_store_float"
  by unfold_locales (simp_all add: FloatArray2_ops.sizeA_def FloatArray2_ops.cell_def FloatArray2_ops.undef_cell_def)

interpretation DoubleArray2_ops: StoreDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale DoubleArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  DoubleArray2_ops.sizeA DoubleArray2_ops.cell DoubleArray2_ops.undef_cell
  rewrites "DoubleArray2_ops.sizeA = 8"
    and "DoubleArray2_ops.cell = store_double"
    and "DoubleArray2_ops.undef_cell = undef_store_double"
  by unfold_locales (simp_all add: DoubleArray2_ops.sizeA_def DoubleArray2_ops.cell_def DoubleArray2_ops.undef_cell_def)

interpretation LongDoubleArray2_ops: StoreLongDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale LongDoubleArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  LongDoubleArray2_ops.sizeA LongDoubleArray2_ops.cell LongDoubleArray2_ops.undef_cell
  rewrites "LongDoubleArray2_ops.sizeA = 16"
    and "LongDoubleArray2_ops.cell = store_long_double"
    and "LongDoubleArray2_ops.undef_cell = undef_store_long_double"
  by unfold_locales (simp_all add: LongDoubleArray2_ops.sizeA_def LongDoubleArray2_ops.cell_def LongDoubleArray2_ops.undef_cell_def)

interpretation FiniteFloatArray2_ops: StoreFiniteFloatAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale FiniteFloatArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteFloatArray2_ops.sizeA FiniteFloatArray2_ops.cell FiniteFloatArray2_ops.undef_cell
  rewrites "FiniteFloatArray2_ops.sizeA = 4"
    and "FiniteFloatArray2_ops.cell = store_finite_float"
    and "FiniteFloatArray2_ops.undef_cell = undef_store_finite_float"
  by unfold_locales (simp_all add: FiniteFloatArray2_ops.sizeA_def FiniteFloatArray2_ops.cell_def FiniteFloatArray2_ops.undef_cell_def)

interpretation FiniteDoubleArray2_ops: StoreFiniteDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale FiniteDoubleArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteDoubleArray2_ops.sizeA FiniteDoubleArray2_ops.cell FiniteDoubleArray2_ops.undef_cell
  rewrites "FiniteDoubleArray2_ops.sizeA = 8"
    and "FiniteDoubleArray2_ops.cell = store_finite_double"
    and "FiniteDoubleArray2_ops.undef_cell = undef_store_finite_double"
  by unfold_locales (simp_all add: FiniteDoubleArray2_ops.sizeA_def FiniteDoubleArray2_ops.cell_def FiniteDoubleArray2_ops.undef_cell_def)

interpretation FiniteLongDoubleArray2_ops: StoreFiniteLongDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale FiniteLongDoubleArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  FiniteLongDoubleArray2_ops.sizeA FiniteLongDoubleArray2_ops.cell FiniteLongDoubleArray2_ops.undef_cell
  rewrites "FiniteLongDoubleArray2_ops.sizeA = 16"
    and "FiniteLongDoubleArray2_ops.cell = store_finite_long_double"
    and "FiniteLongDoubleArray2_ops.undef_cell = undef_store_finite_long_double"
  by unfold_locales (simp_all add: FiniteLongDoubleArray2_ops.sizeA_def FiniteLongDoubleArray2_ops.cell_def FiniteLongDoubleArray2_ops.undef_cell_def)

interpretation PtrArray2_ops: StorePtrAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale PtrArray2: Array2Lib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  PtrArray2_ops.sizeA PtrArray2_ops.cell PtrArray2_ops.undef_cell
  rewrites "PtrArray2_ops.sizeA = ptr_size_Z"
    and "PtrArray2_ops.cell = store_ptr"
    and "PtrArray2_ops.undef_cell = undef_store_ptr"
  by unfold_locales (simp_all add: PtrArray2_ops.sizeA_def PtrArray2_ops.cell_def PtrArray2_ops.undef_cell_def)

end

locale Array2LibSig = Array2LibCoreSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: Array2LibSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end



end
