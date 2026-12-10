theory GraphLibCore
  imports Array2Lib PtrArray2Lib
begin

text \<open>Matrix storage and graph views. Contiguous matrices and pointer-row
matrices remain distinct; graph views use an arbitrary relation.\<close>

locale GraphLibCoreSig_Internal = Array2LibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  PtrArray2LibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale GraphLibCoreSig = Array2LibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  PtrArray2LibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: GraphLibCoreSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

context
begin
local_setup \<open>Local_Theory.map_background_naming
  (Name_Space.mandatory_path "GraphLibCoreSig")\<close>

definition vertex_index :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "vertex_index n v \<longleftrightarrow> 0 \<le> v \<and> v < n"

definition matrix_cell :: "'a list list \<Rightarrow> 'a \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a" where
  "matrix_cell rows d u v = Znth v (Znth u rows []) d"

definition matrix_shape :: "int \<Rightarrow> 'a list list \<Rightarrow> bool" where
  "matrix_shape n rows \<longleftrightarrow> Zlength rows = n \<and>
    (\<forall>i. vertex_index n i \<longrightarrow> Zlength (Znth i rows []) = n)"

end

setup \<open>Sign.add_path "GraphLibCoreSig"\<close>

record 'a matrix_layout =
  matrix_size :: int
  matrix_rows :: "'a list list"

abbreviation mkMatrixLayout :: "int \<Rightarrow> 'a list list \<Rightarrow> 'a matrix_layout" where
  "mkMatrixLayout n rows \<equiv> \<lparr>matrix_size = n, matrix_rows = rows\<rparr>"

locale MATRIX_LAYOUT_STORE =
  fixes layout_size :: "'layout \<Rightarrow> int"
    and layout_rows :: "'layout \<Rightarrow> 'cell list list"
    and layout_rep :: "addr \<Rightarrow> 'layout \<Rightarrow> 'm Model_L"

setup \<open>Sign.add_path "MatrixLayoutStore"\<close>
type_synonym 'a Cell = "'a"
type_synonym 'a Layout = "'a matrix_layout"
setup \<open>Sign.parent_path\<close>

locale MatrixLayoutStore_Internal =
  CellArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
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

definition layout_size :: "'a matrix_layout \<Rightarrow> int" where
  "layout_size = matrix_size"

definition layout_rows :: "'a matrix_layout \<Rightarrow> 'a list list" where
  "layout_rows = matrix_rows"

definition layout_rep :: "addr \<Rightarrow> 'a matrix_layout \<Rightarrow> 'm Model_L" where
  "layout_rep matrix layout =
    CellArray2.full matrix (layout_size layout) (layout_size layout) (layout_rows layout)"

sublocale MATRIX_LAYOUT_STORE layout_size layout_rows layout_rep
  by unfold_locales

end

locale MatrixLayoutStore = CellArray2: Array2Lib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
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

sublocale retained?: MatrixLayoutStore_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" sizeA storeA undefstoreA
  by unfold_locales

end



locale MatrixRowsRepLib_Internal = CellArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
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

notation CellArray2.andp (infixl "&&" 65)
notation CellArray2.coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation CellArray2.derivable1 (infix "|--" 40)

definition matrix_rep :: "int \<Rightarrow> addr \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "matrix_rep n matrix rows = CellArray2.full matrix n n rows"

definition store_graph ::
  "int \<Rightarrow> ('a list list \<Rightarrow> bool) \<Rightarrow> addr \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "store_graph n model matrix rows = \<lceil>model rows\<rceil>\<^sub>p && matrix_rep n matrix rows"

lemma store_graph_elim_matrix:
  "store_graph n model matrix rows |--
    \<lceil>model rows\<rceil>\<^sub>p && matrix_rep n matrix rows"
  unfolding store_graph_def unfolding CellArray2.derivable1_def by blast

lemma store_graph_elim:
  "store_graph n model matrix rows |-- \<lceil>model rows\<rceil>\<^sub>p && CellArray2.full matrix n n rows"
  unfolding store_graph_def matrix_rep_def unfolding CellArray2.derivable1_def by blast

lemma store_graph_model:
  "store_graph n model matrix rows |-- \<lceil>model rows\<rceil>\<^sub>p"
  unfolding store_graph_def CellArray2.derivable1_def CellArray2.andp_def CellArray2.coq_prop_def by blast

lemma store_graph_intro_matrix:
  assumes "model rows"
  shows "matrix_rep n matrix rows |-- store_graph n model matrix rows"
  using assms unfolding store_graph_def CellArray2.derivable1_def CellArray2.andp_def CellArray2.coq_prop_def by blast

lemma store_graph_intro:
  assumes "model rows"
  shows "CellArray2.full matrix n n rows |-- store_graph n model matrix rows"
  using assms unfolding store_graph_def matrix_rep_def CellArray2.derivable1_def CellArray2.andp_def CellArray2.coq_prop_def by blast

end

locale MatrixRowsRepLib = CellArray2: Array2Lib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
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

sublocale retained?: MatrixRowsRepLib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" sizeA storeA undefstoreA
  by unfold_locales

end



locale MatrixPtrRowsRepLib_Internal = CellPtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA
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

notation CellPtrArray2.andp (infixl "&&" 65)
notation CellPtrArray2.coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation CellPtrArray2.derivable1 (infix "|--" 40)

definition matrix_rep :: "int \<Rightarrow> addr \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "matrix_rep n matrix rows = CellPtrArray2.full matrix n rows"

definition store_graph ::
  "int \<Rightarrow> ('a list list \<Rightarrow> bool) \<Rightarrow> addr \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "store_graph n model matrix rows = \<lceil>model rows\<rceil>\<^sub>p && matrix_rep n matrix rows"

lemma store_graph_elim_matrix:
  "store_graph n model matrix rows |--
    \<lceil>model rows\<rceil>\<^sub>p && matrix_rep n matrix rows"
  unfolding store_graph_def unfolding CellPtrArray2.derivable1_def by blast

lemma store_graph_elim:
  "store_graph n model matrix rows |-- \<lceil>model rows\<rceil>\<^sub>p && CellPtrArray2.full matrix n rows"
  unfolding store_graph_def matrix_rep_def unfolding CellPtrArray2.derivable1_def by blast

lemma store_graph_model:
  "store_graph n model matrix rows |-- \<lceil>model rows\<rceil>\<^sub>p"
  unfolding store_graph_def CellPtrArray2.derivable1_def CellPtrArray2.andp_def CellPtrArray2.coq_prop_def by blast

lemma store_graph_intro_matrix:
  assumes "model rows"
  shows "matrix_rep n matrix rows |-- store_graph n model matrix rows"
  using assms unfolding store_graph_def CellPtrArray2.derivable1_def CellPtrArray2.andp_def CellPtrArray2.coq_prop_def by blast

lemma store_graph_intro:
  assumes "model rows"
  shows "CellPtrArray2.full matrix n rows |-- store_graph n model matrix rows"
  using assms unfolding store_graph_def matrix_rep_def CellPtrArray2.derivable1_def CellPtrArray2.andp_def CellPtrArray2.coq_prop_def by blast

end

locale MatrixPtrRowsRepLib = CellPtrArray2: PtrArray2Lib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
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

sublocale retained?: MatrixPtrRowsRepLib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales

end



locale MATRIX_GRAPH_VIEW =
  fixes storage_size :: "'g \<Rightarrow> int"
    and graph_wf :: "'g \<Rightarrow> bool"
    and vertex_valid :: "'g \<Rightarrow> int \<Rightarrow> bool"
    and cell_default :: 'cell
    and cell_valid :: "'cell \<Rightarrow> bool"
    and cell_view :: "'cell \<Rightarrow> 'view"
    and graph_view :: "'g \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'view"
    and view_rel :: "'view \<Rightarrow> 'view \<Rightarrow> bool"
  assumes vertex_valid_storage:
    "graph_wf g \<Longrightarrow> vertex_valid g v \<Longrightarrow> GraphLibCoreSig.vertex_index (storage_size g) v"

setup \<open>Sign.add_path "MatrixGraphModelLib"\<close>
type_synonym 'a G = "'a"
type_synonym 'a Layout = "'a"
setup \<open>Sign.parent_path\<close>

locale MatrixGraphModelLib =
  MLS: MATRIX_LAYOUT_STORE layout_size layout_rows layout_rep
  for layout_size :: "'layout \<Rightarrow> int"
    and layout_rows :: "'layout \<Rightarrow> 'cell list list"
    and layout_rep :: "addr \<Rightarrow> 'layout \<Rightarrow> 'm Model_L" +
  fixes storage_size :: "'g \<Rightarrow> int"
    and graph_wf :: "'g \<Rightarrow> bool"
    and vertex_valid :: "'g \<Rightarrow> int \<Rightarrow> bool"
    and cell_default :: 'cell
    and cell_valid :: "'cell \<Rightarrow> bool"
    and cell_view :: "'cell \<Rightarrow> 'view"
    and graph_view :: "'g \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'view"
    and view_rel :: "'view \<Rightarrow> 'view \<Rightarrow> bool"
begin

definition cell :: "'layout \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'cell" where
  "cell layout u v = GraphLibCoreSig.matrix_cell (layout_rows layout) cell_default u v"

definition cells_valid :: "'g \<Rightarrow> 'layout \<Rightarrow> bool" where
  "cells_valid g layout \<longleftrightarrow> (\<forall>i j.
    GraphLibCoreSig.vertex_index (layout_size layout) i \<longrightarrow>
    GraphLibCoreSig.vertex_index (layout_size layout) j \<longrightarrow> cell_valid (cell layout i j))"

definition model :: "'g \<Rightarrow> 'layout \<Rightarrow> bool" where
  "model g layout \<longleftrightarrow>
    graph_wf g \<and> layout_size layout = storage_size g \<and>
    GraphLibCoreSig.matrix_shape (layout_size layout) (layout_rows layout) \<and> cells_valid g layout \<and>
    (\<forall>u v. vertex_valid g u \<longrightarrow> vertex_valid g v \<longrightarrow>
      view_rel (cell_view (cell layout u v)) (graph_view g u v))"

lemma model_graph_wf: "model g layout \<Longrightarrow> graph_wf g"
  unfolding model_def by blast

lemma model_size: "model g layout \<Longrightarrow> layout_size layout = storage_size g"
  unfolding model_def by blast

lemma model_shape:
  "model g layout \<Longrightarrow> GraphLibCoreSig.matrix_shape (layout_size layout) (layout_rows layout)"
  unfolding model_def by blast

lemma model_cell_valid:
  "model g layout \<Longrightarrow> GraphLibCoreSig.vertex_index (layout_size layout) i \<Longrightarrow>
    GraphLibCoreSig.vertex_index (layout_size layout) j \<Longrightarrow> cell_valid (cell layout i j)"
  unfolding model_def cells_valid_def by blast

lemma model_view:
  "model g layout \<Longrightarrow> vertex_valid g u \<Longrightarrow> vertex_valid g v \<Longrightarrow>
    view_rel (cell_view (cell layout u v)) (graph_view g u v)"
  unfolding model_def by blast

context
  assumes MGV: "MATRIX_GRAPH_VIEW storage_size graph_wf vertex_valid"
begin

lemma model_active_cell_valid:
  assumes "model g layout" "vertex_valid g u" "vertex_valid g v"
  shows "cell_valid (cell layout u v)"
proof -
  interpret MGV: MATRIX_GRAPH_VIEW storage_size graph_wf vertex_valid
    cell_default cell_valid cell_view graph_view view_rel by fact
  have wf: "graph_wf g" using assms(1) by (rule model_graph_wf)
  have size: "layout_size layout = storage_size g" using assms(1) by (rule model_size)
  have u: "GraphLibCoreSig.vertex_index (layout_size layout) u"
    using MGV.vertex_valid_storage[OF wf assms(2)] by (simp only: size)
  have v: "GraphLibCoreSig.vertex_index (layout_size layout) v"
    using MGV.vertex_valid_storage[OF wf assms(3)] by (simp only: size)
  show ?thesis by (rule model_cell_valid[OF assms(1) u v])
qed

end
end

definition bit_cell :: "int \<Rightarrow> bool" where
  "bit_cell x \<longleftrightarrow> x = 0 \<or> x = 1"

locale BOOLEAN_MATRIX_GRAPH =
  fixes vertex_count :: "'g \<Rightarrow> int"
    and graph_wf :: "'g \<Rightarrow> bool"
    and vertex_valid :: "'g \<Rightarrow> int \<Rightarrow> bool"
    and graph_step :: "'g \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
  assumes vertex_valid_count:
    "graph_wf g \<Longrightarrow> vertex_valid g v \<Longrightarrow> GraphLibCoreSig.vertex_index (vertex_count g) v"

setup \<open>Sign.add_path "BooleanMatrixGraphView"\<close>
type_synonym Cell = int
type_synonym 'a G = "'a"
type_synonym View = bool
setup \<open>Sign.parent_path\<close>

locale BooleanMatrixGraphView =
  fixes vertex_count :: "'g \<Rightarrow> int"
    and graph_wf :: "'g \<Rightarrow> bool"
    and vertex_valid :: "'g \<Rightarrow> int \<Rightarrow> bool"
    and graph_step :: "'g \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
begin

definition storage_size :: "'g \<Rightarrow> int" where "storage_size = vertex_count"
definition cell_default :: int where "cell_default = 0"
definition cell_valid :: "int \<Rightarrow> bool" where "cell_valid = bit_cell"
definition cell_view :: "int \<Rightarrow> bool" where "cell_view x \<longleftrightarrow> x = 1"
definition graph_view :: "'g \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "graph_view = graph_step"
definition view_rel :: "bool \<Rightarrow> bool \<Rightarrow> bool" where
  "view_rel P Q \<longleftrightarrow> (P \<longleftrightarrow> Q)"

context
  assumes BG: "BOOLEAN_MATRIX_GRAPH vertex_count graph_wf vertex_valid"
begin

lemma vertex_valid_storage:
  "graph_wf g \<Longrightarrow> vertex_valid g v \<Longrightarrow> GraphLibCoreSig.vertex_index (storage_size g) v"
  unfolding storage_size_def by (rule BOOLEAN_MATRIX_GRAPH.vertex_valid_count[OF BG])

interpretation MATRIX_GRAPH_VIEW storage_size graph_wf vertex_valid
  cell_default cell_valid cell_view graph_view view_rel
  by unfold_locales (rule vertex_valid_storage; assumption)

end
end

locale BooleanMatrixGraphModelLib =
  MLS: MATRIX_LAYOUT_STORE layout_size layout_rows layout_rep +
  MGV: BooleanMatrixGraphView vertex_count graph_wf vertex_valid graph_step
  for layout_size :: "'layout \<Rightarrow> int"
    and layout_rows :: "'layout \<Rightarrow> int list list"
    and layout_rep :: "addr \<Rightarrow> 'layout \<Rightarrow> 'm Model_L"
    and vertex_count :: "'g \<Rightarrow> int"
    and graph_wf :: "'g \<Rightarrow> bool"
    and vertex_valid :: "'g \<Rightarrow> int \<Rightarrow> bool"
    and graph_step :: "'g \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
begin

sublocale MCore: MatrixGraphModelLib layout_size layout_rows layout_rep
  MGV.storage_size graph_wf vertex_valid
  MGV.cell_default MGV.cell_valid MGV.cell_view MGV.graph_view MGV.view_rel
  by unfold_locales

definition boolean_model :: "'g \<Rightarrow> 'layout \<Rightarrow> bool" where
  "boolean_model = MCore.model"

lemma model_step:
  "MCore.model g layout \<Longrightarrow> vertex_valid g u \<Longrightarrow> vertex_valid g v \<Longrightarrow>
    (MCore.cell layout u v = 1 \<longleftrightarrow> graph_step g u v)"
  using MCore.model_view
  unfolding MGV.cell_view_def MGV.graph_view_def MGV.view_rel_def by blast

context
  assumes BG: "BOOLEAN_MATRIX_GRAPH vertex_count graph_wf vertex_valid"
begin

lemma model_bit_cell:
  "MCore.model g layout \<Longrightarrow> vertex_valid g u \<Longrightarrow> vertex_valid g v \<Longrightarrow>
    bit_cell (MCore.cell layout u v)"
proof -
  interpret BG: BOOLEAN_MATRIX_GRAPH vertex_count graph_wf vertex_valid graph_step by fact
  have view: "MATRIX_GRAPH_VIEW MGV.storage_size graph_wf vertex_valid"
    by unfold_locales
      (simp only: MGV.storage_size_def; rule BG.vertex_valid_count; assumption)
  show "MCore.model g layout \<Longrightarrow> vertex_valid g u \<Longrightarrow> vertex_valid g v \<Longrightarrow>
    bit_cell (MCore.cell layout u v)"
    using MCore.model_active_cell_valid[OF view] unfolding MGV.cell_valid_def .
qed

end
end

setup \<open>Sign.parent_path\<close>

end

