theory Printer_String_Instances
  imports IsabellePrinterPrelude
begin

text \<open>Literal-pool operations retain the source contract, including its collapse
  for invalid literals. No concrete literal pool or address layout is selected.\<close>

locale QCP32BE_String_Operations = QCP32BE_Operations
begin
abbreviation GlobalStrings where "GlobalStrings \<equiv> SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings"
abbreviation GlobalStrings_missing where "GlobalStrings_missing \<equiv> SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings_missing"
end

locale QCP32BE_String_Rules = QCP32BE_Rules + QCP32BE_String_Operations
begin
sublocale strings?: StringLibSig_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings_missing
  using SimpleCSeparationLogic.naive_C_Rules32.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)
end

locale QCP32LE_String_Operations = QCP32LE_Operations
begin
abbreviation GlobalStrings where "GlobalStrings \<equiv> SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings"
abbreviation GlobalStrings_missing where "GlobalStrings_missing \<equiv> SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings_missing"
end

locale QCP32LE_String_Rules = QCP32LE_Rules + QCP32LE_String_Operations
begin
sublocale strings?: StringLibSig_Internal CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64 CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings SimpleCSeparationLogic.naive_C_Rules32.GlobalStrings_missing
  using SimpleCSeparationLogic.naive_C_Rules32.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)
end

locale QCP64BE_String_Operations = QCP64BE_Operations
begin
abbreviation GlobalStrings where "GlobalStrings \<equiv> SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings"
abbreviation GlobalStrings_missing where "GlobalStrings_missing \<equiv> SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings_missing"
end

locale QCP64BE_String_Rules = QCP64BE_Rules + QCP64BE_String_Operations
begin
sublocale strings?: StringLibSig_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings_missing
  using SimpleCSeparationLogic.naive_C_Rules64.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)
end

locale QCP64LE_String_Operations = QCP64LE_Operations
begin
abbreviation GlobalStrings where "GlobalStrings \<equiv> SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings"
abbreviation GlobalStrings_missing where "GlobalStrings_missing \<equiv> SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings_missing"
end

locale QCP64LE_String_Rules = QCP64LE_Rules + QCP64LE_String_Operations
begin
sublocale strings?: StringLibSig_Internal CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64 CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings SimpleCSeparationLogic.naive_C_Rules64.GlobalStrings_missing
  using SimpleCSeparationLogic.naive_C_Rules64.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)
end

end

