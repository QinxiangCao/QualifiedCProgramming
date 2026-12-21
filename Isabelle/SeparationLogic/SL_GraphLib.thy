theory SL_GraphLib
  imports GraphLibCore
begin

text \<open>Public integer matrix storage instances. The theory name distinguishes
this SimpleC storage interface from the independent graph theory library.\<close>

locale GraphLibSig_Internal = GraphLibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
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

interpretation IntElement: StoreIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  by unfold_locales

sublocale IntMatrixLayoutStore: GraphLibCoreSig.MatrixLayoutStore_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  IntElement.sizeA IntElement.cell IntElement.undef_cell
  rewrites "IntElement.sizeA = 4"
    and "IntElement.cell = store_int"
    and "IntElement.undef_cell = undef_store_int"
  by unfold_locales (simp_all add: IntElement.sizeA_def IntElement.cell_def IntElement.undef_cell_def)

sublocale IntMatrixRowsRep: GraphLibCoreSig.MatrixRowsRepLib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  IntElement.sizeA IntElement.cell IntElement.undef_cell
  rewrites "IntElement.sizeA = 4"
    and "IntElement.cell = store_int"
    and "IntElement.undef_cell = undef_store_int"
  by unfold_locales (simp_all add: IntElement.sizeA_def IntElement.cell_def IntElement.undef_cell_def)

sublocale IntPtrMatrixRowsRep: GraphLibCoreSig.MatrixPtrRowsRepLib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64
  IntElement.sizeA IntElement.cell IntElement.undef_cell
  rewrites "IntElement.sizeA = 4"
    and "IntElement.cell = store_int"
    and "IntElement.undef_cell = undef_store_int"
  by unfold_locales (simp_all add: IntElement.sizeA_def IntElement.cell_def IntElement.undef_cell_def)

end

locale GraphLibSig = GraphLibCoreSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: GraphLibSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)"
  by unfold_locales

end



setup \<open>Sign.add_path "GraphLibSig"\<close>

locale BooleanIntMatrixGraphModelLib_Internal =
  GraphLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 +
  BG: GraphLibCoreSig.BOOLEAN_MATRIX_GRAPH vertex_count graph_wf vertex_valid graph_step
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
    and vertex_count :: "'g \<Rightarrow> int"
    and graph_wf :: "'g \<Rightarrow> bool"
    and vertex_valid :: "'g \<Rightarrow> int \<Rightarrow> bool"
    and graph_step :: "'g \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
begin

sublocale GraphLibCoreSig.BooleanMatrixGraphModelLib
  "IntMatrixLayoutStore.layout_size :: int GraphLibCoreSig.matrix_layout \<Rightarrow> int"
  IntMatrixLayoutStore.layout_rows IntMatrixLayoutStore.layout_rep
  vertex_count graph_wf vertex_valid graph_step
  by unfold_locales

end

locale BooleanIntMatrixGraphModelLib = GraphLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  BG: GraphLibCoreSig.BOOLEAN_MATRIX_GRAPH vertex_count graph_wf vertex_valid graph_step
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and vertex_count :: "'g \<Rightarrow> int"
    and graph_wf :: "'g \<Rightarrow> bool"
    and vertex_valid :: "'g \<Rightarrow> int \<Rightarrow> bool"
    and graph_step :: "'g \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
begin

sublocale retained?: BooleanIntMatrixGraphModelLib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" vertex_count graph_wf vertex_valid graph_step
  by unfold_locales

end



setup \<open>Sign.parent_path\<close>

end

