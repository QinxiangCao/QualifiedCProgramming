theory IsabellePrinterPrelude
  imports Printer_Integer Printer_Indexed_Values "SimpleC_SL.SimpleCSeparationLogic"
begin
ML_file "Printer_External_Syntax.ML"
named_theorems qcp_strategy_proofs "Independently proved strategy correctness conditions"
interpretation source_memory: FunAssertion.SL by unfold_locales

locale QCP_Operations_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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
begin

abbreviation (input) qcp_sac_sepcon where "qcp_sac_sepcon \<equiv> sepcon"

abbreviation (input) qcp_sac_wand where "qcp_sac_wand \<equiv> wand"

abbreviation (input) qcp_sac_emp where "qcp_sac_emp \<equiv> emp"

sublocale BoolCell: StoreBoolAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale CharCell: StoreCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale UCharCell: StoreUCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale ShortCell: StoreShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale UShortCell: StoreUShortAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale IntCell: StoreIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale UIntCell: StoreUIntAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale Int64Cell: StoreInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale UInt64Cell: StoreUInt64AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale Int128Cell: StoreInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale UInt128Cell: StoreUInt128AsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale PtrCell: StorePtrAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale BoolArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 BoolCell.sizeA BoolCell.storeA BoolCell.undefstoreA by unfold_locales

sublocale BoolArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 BoolCell.sizeA BoolCell.storeA BoolCell.undefstoreA by unfold_locales

sublocale BoolArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 BoolCell.sizeA BoolCell.storeA BoolCell.undefstoreA by unfold_locales

sublocale CharArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 CharCell.sizeA CharCell.storeA CharCell.undefstoreA by unfold_locales

sublocale CharArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 CharCell.sizeA CharCell.storeA CharCell.undefstoreA by unfold_locales

sublocale CharArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 CharCell.sizeA CharCell.storeA CharCell.undefstoreA by unfold_locales

sublocale UCharArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UCharCell.sizeA UCharCell.storeA UCharCell.undefstoreA by unfold_locales

sublocale UCharArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UCharCell.sizeA UCharCell.storeA UCharCell.undefstoreA by unfold_locales

sublocale UCharArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UCharCell.sizeA UCharCell.storeA UCharCell.undefstoreA by unfold_locales

sublocale ShortArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 ShortCell.sizeA ShortCell.storeA ShortCell.undefstoreA by unfold_locales

sublocale ShortArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 ShortCell.sizeA ShortCell.storeA ShortCell.undefstoreA by unfold_locales

sublocale ShortArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 ShortCell.sizeA ShortCell.storeA ShortCell.undefstoreA by unfold_locales

sublocale UShortArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UShortCell.sizeA UShortCell.storeA UShortCell.undefstoreA by unfold_locales

sublocale UShortArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UShortCell.sizeA UShortCell.storeA UShortCell.undefstoreA by unfold_locales

sublocale UShortArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UShortCell.sizeA UShortCell.storeA UShortCell.undefstoreA by unfold_locales

sublocale IntArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 IntCell.sizeA IntCell.storeA IntCell.undefstoreA by unfold_locales

sublocale IntArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 IntCell.sizeA IntCell.storeA IntCell.undefstoreA by unfold_locales

sublocale IntArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 IntCell.sizeA IntCell.storeA IntCell.undefstoreA by unfold_locales

sublocale UIntArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UIntCell.sizeA UIntCell.storeA UIntCell.undefstoreA by unfold_locales

sublocale UIntArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UIntCell.sizeA UIntCell.storeA UIntCell.undefstoreA by unfold_locales

sublocale UIntArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UIntCell.sizeA UIntCell.storeA UIntCell.undefstoreA by unfold_locales

sublocale Int64Array: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 Int64Cell.sizeA Int64Cell.storeA Int64Cell.undefstoreA by unfold_locales

sublocale Int64Array2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 Int64Cell.sizeA Int64Cell.storeA Int64Cell.undefstoreA by unfold_locales

sublocale Int64Array3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 Int64Cell.sizeA Int64Cell.storeA Int64Cell.undefstoreA by unfold_locales

sublocale UInt64Array: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UInt64Cell.sizeA UInt64Cell.storeA UInt64Cell.undefstoreA by unfold_locales

sublocale UInt64Array2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UInt64Cell.sizeA UInt64Cell.storeA UInt64Cell.undefstoreA by unfold_locales

sublocale UInt64Array3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UInt64Cell.sizeA UInt64Cell.storeA UInt64Cell.undefstoreA by unfold_locales

sublocale Int128Array: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 Int128Cell.sizeA Int128Cell.storeA Int128Cell.undefstoreA by unfold_locales

sublocale Int128Array2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 Int128Cell.sizeA Int128Cell.storeA Int128Cell.undefstoreA by unfold_locales

sublocale Int128Array3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 Int128Cell.sizeA Int128Cell.storeA Int128Cell.undefstoreA by unfold_locales

sublocale UInt128Array: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UInt128Cell.sizeA UInt128Cell.storeA UInt128Cell.undefstoreA by unfold_locales

sublocale UInt128Array2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UInt128Cell.sizeA UInt128Cell.storeA UInt128Cell.undefstoreA by unfold_locales

sublocale UInt128Array3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 UInt128Cell.sizeA UInt128Cell.storeA UInt128Cell.undefstoreA by unfold_locales

sublocale PtrArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 PtrCell.sizeA PtrCell.storeA PtrCell.undefstoreA by unfold_locales

sublocale PtrArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 PtrCell.sizeA PtrCell.storeA PtrCell.undefstoreA by unfold_locales

sublocale PtrArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 PtrCell.sizeA PtrCell.storeA PtrCell.undefstoreA by unfold_locales

sublocale BoolPtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv BoolCell.sizeA BoolCell.storeA BoolCell.undefstoreA by unfold_locales

sublocale CharPtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv CharCell.sizeA CharCell.storeA CharCell.undefstoreA by unfold_locales

sublocale UCharPtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv UCharCell.sizeA UCharCell.storeA UCharCell.undefstoreA by unfold_locales

sublocale ShortPtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv ShortCell.sizeA ShortCell.storeA ShortCell.undefstoreA by unfold_locales

sublocale UShortPtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv UShortCell.sizeA UShortCell.storeA UShortCell.undefstoreA by unfold_locales

sublocale IntPtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv IntCell.sizeA IntCell.storeA IntCell.undefstoreA by unfold_locales

sublocale UIntPtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv UIntCell.sizeA UIntCell.storeA UIntCell.undefstoreA by unfold_locales

sublocale Int64PtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv Int64Cell.sizeA Int64Cell.storeA Int64Cell.undefstoreA by unfold_locales

sublocale UInt64PtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv UInt64Cell.sizeA UInt64Cell.storeA UInt64Cell.undefstoreA by unfold_locales

sublocale Int128PtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv Int128Cell.sizeA Int128Cell.storeA Int128Cell.undefstoreA by unfold_locales

sublocale UInt128PtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv UInt128Cell.sizeA UInt128Cell.storeA UInt128Cell.undefstoreA by unfold_locales

sublocale PtrPtrArray2: PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv PtrCell.sizeA PtrCell.storeA PtrCell.undefstoreA by unfold_locales

sublocale FloatCell: StoreFloatAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale FloatArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 FloatCell.sizeA FloatCell.storeA FloatCell.undefstoreA by unfold_locales

sublocale FloatArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 FloatCell.sizeA FloatCell.storeA FloatCell.undefstoreA by unfold_locales

sublocale FloatArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 FloatCell.sizeA FloatCell.storeA FloatCell.undefstoreA by unfold_locales

sublocale DoubleCell: StoreDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale DoubleArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 DoubleCell.sizeA DoubleCell.storeA DoubleCell.undefstoreA by unfold_locales

sublocale DoubleArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 DoubleCell.sizeA DoubleCell.storeA DoubleCell.undefstoreA by unfold_locales

sublocale DoubleArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 DoubleCell.sizeA DoubleCell.storeA DoubleCell.undefstoreA by unfold_locales

sublocale LongDoubleCell: StoreLongDoubleAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv by unfold_locales

sublocale LongDoubleArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 LongDoubleCell.sizeA LongDoubleCell.storeA LongDoubleCell.undefstoreA by unfold_locales

sublocale LongDoubleArray2: Array2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 LongDoubleCell.sizeA LongDoubleCell.storeA LongDoubleCell.undefstoreA by unfold_locales

sublocale LongDoubleArray3: Array3Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 LongDoubleCell.sizeA LongDoubleCell.storeA LongDoubleCell.undefstoreA by unfold_locales

sublocale strings?: StringLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

end

parse_translation \<open>
  let
    fun store name ctxt [p, v] = Syntax.read_term ctxt name $ p $ v
      | store _ _ ts = raise TERM ("Printer typed-store arity", ts);
    fun undef name ctxt [p] = Syntax.read_term ctxt name $ p
      | undef _ _ ts = raise TERM ("Printer undefined-store arity", ts);
  in
    [("_printer_store_int", store "store_int"),
     ("_printer_undef_int", undef "undef_store_int"),
     ("_printer_store_ptr", store "store_ptr"),
     ("_printer_undef_ptr", undef "undef_store_ptr")]
  end
\<close>

bundle qcp_c_notation
begin
unbundle simplec_c_notation
end

bundle qcp_integer_notation
begin
unbundle bit_operations_syntax
notation zquot (infixl "\<div>" 70)
notation zrem (infixl "%" 70)
end

bundle qcp_typed_store
begin
syntax
  "_printer_store_int" :: "logic \<Rightarrow> logic \<Rightarrow> logic"
    ("_ # INT |-> _" [76, 76] 75)
  "_printer_undef_int" :: "logic \<Rightarrow> logic"
    ("_ # INT |->'_" [76] 75)
  "_printer_store_ptr" :: "logic \<Rightarrow> logic \<Rightarrow> logic"
    ("_ # PTR |-> _" [76, 76] 75)
  "_printer_undef_ptr" :: "logic \<Rightarrow> logic"
    ("_ # PTR |->'_" [76] 75)
end

bundle qcp_sac
begin
declaration \<open>fn _ => Context.mapping I (fn ctxt =>
    let
      fun op_term name = Proof_Context.read_const {proper = false, strict = false} ctxt name;
      fun pure_op name =
        let val canonical = op_term ("Interface.DerivedNamesSig." ^ name)
          fun expanded term = Envir.beta_eta_contract (Proof_Context.expand_abbrevs ctxt term)
        in case try op_term name of
          SOME term => if Term.aconv_untyped (expanded term, expanded canonical)
            then term else canonical
        | _ => canonical
        end;
      fun spatial_group names = (case try (map op_term) names of
          SOME terms => if map (length o binder_types o fastype_of) terms = [2, 2, 0]
            then SOME terms else NONE
        | NONE => NONE);
      val direct_spatial = spatial_group ["sepcon", "wand", "emp"];
      val selected_spatial = spatial_group ["qcp_sac_sepcon", "qcp_sac_wand", "qcp_sac_emp"];
      val spatial = (case direct_spatial of SOME terms => SOME terms | NONE => selected_spatial);
      val pure_specs =
        [("coq_prop", Mixfix (Input.string "PURE _", [100], 100, Position.no_range)),
         ("exp", Binder (Input.string "EX ", 10, 10, Position.no_range)),
         ("allp", Binder (Input.string "ALL ", 10, 10, Position.no_range))];
      fun spatial_patterns_of [sep, wand, emp] =
            [(sep, Infixl (Input.string "**", 75, Position.no_range)),
             (wand, Infixr (Input.string "-*", 60, Position.no_range)),
             (emp, Mixfix (Input.string "emp", [], 1000, Position.no_range))]
        | spatial_patterns_of _ = [];
      val spatial_patterns = maps spatial_patterns_of (the_list spatial);
      val extra_specs =
        [("derivable1", Infix (Input.string "|--", 40, Position.no_range)),
         ("logic_equiv", Infix (Input.string "--||--", 39, Position.no_range)),
         ("andp", Infixl (Input.string "&&", 65, Position.no_range)),
         ("orp", Infixl (Input.string "||", 60, Position.no_range)),
         ("truep", Mixfix (Input.string "TT", [], 1000, Position.no_range)),
         ("coq_prop",
           Mixfix (Input.string "\<lceil>_\<rceil>\<^sub>p", [0], 1000, Position.no_range))];
      fun existing_infix name mixfix =
        let
          val expected = (case mixfix of
              Infix (text, pri, _) => SOME (Printer.No_Assoc, fst (Input.source_content text), pri)
            | Infixl (text, pri, _) => SOME (Printer.Left_Assoc, fst (Input.source_content text), pri)
            | Infixr (text, pri, _) => SOME (Printer.Right_Assoc, fst (Input.source_content text), pri)
            | _ => NONE);
          fun matches (Const (constant, _)) =
                (case (expected, Printer.get_infix (Syntax.prtabs (Proof_Context.syntax_of ctxt))
                    (Lexicon.mark_const constant)) of
                  (SOME (_, d, _), SOME {delim, ...}) => d = delim
                | _ => false)
            | matches _ = false;
        in matches (pure_op name) orelse matches (op_term ("Interface.DerivedNamesSig." ^ name)) end;
      val specs = pure_specs @ extra_specs
        |> filter_out (fn (name, mixfix) => existing_infix name mixfix);
      val patterns = spatial_patterns @ map (fn (name, mixfix) => (pure_op name, mixfix)) specs;
      val removals = patterns @ maps spatial_patterns_of (the_list direct_spatial @ the_list selected_spatial) @ map (fn (name, mixfix) =>
        (op_term ("Interface.DerivedNamesSig." ^ name), mixfix)) specs;
    in ctxt |> Proof_Context.notation false Syntax.mode_default removals
      |> Proof_Context.notation true Syntax.mode_default patterns
    end)\<close>
end

locale QCP_Rules_Internal = Array3LibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv + PtrArray2LibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv + QCP_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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

locale QCP32BE_Operations_Internal = QCP_Operations_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale QCP32BE_Rules_Internal = QCP_Rules_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale QCP32BE_Operations = QCP32BE_Operations_Internal CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv

locale QCP32BE_Rules = QCP32BE_Operations
begin
sublocale rules?: QCP32BE_Rules_Internal CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales
end

locale QCP32LE_Operations_Internal = QCP_Operations_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale QCP32LE_Rules_Internal = QCP_Rules_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale QCP32LE_Operations = QCP32LE_Operations_Internal CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv

locale QCP32LE_Rules = QCP32LE_Operations
begin
sublocale rules?: QCP32LE_Rules_Internal CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales
end

locale QCP64BE_Operations_Internal = QCP_Operations_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale QCP64BE_Rules_Internal = QCP_Rules_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale QCP64BE_Operations = QCP64BE_Operations_Internal CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv

locale QCP64BE_Rules = QCP64BE_Operations
begin
sublocale rules?: QCP64BE_Rules_Internal CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales
end

locale QCP64LE_Operations_Internal = QCP_Operations_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale QCP64LE_Rules_Internal = QCP_Rules_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"

locale QCP64LE_Operations = QCP64LE_Operations_Internal CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv

locale QCP64LE_Rules = QCP64LE_Operations
begin
sublocale rules?: QCP64LE_Rules_Internal CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales
end

end
