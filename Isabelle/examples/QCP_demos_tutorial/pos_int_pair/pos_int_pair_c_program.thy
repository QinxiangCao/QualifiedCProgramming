theory pos_int_pair_c_program
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "pos_int_pair_h_program"
begin

definition LocalLayoutFragment :: c_layout_fragment where
  "LocalLayoutFragment = \<lparr>
    fragment_sizeof_struct_type = (\<lambda>n. if n = ''int_pair'' then Some 8 else
      None),
    fragment_sizeof_union_type = (\<lambda>n. None),
    fragment_sizeof_enum_type = (\<lambda>n. None),
    fragment_sizeof_alias_type = (\<lambda>n. if n = ''__uint128_t'' then Some 16 else
      if n = ''__int128_t'' then Some 16 else
      if n = ''int_pair'' then Some 8 else
      None),
    fragment_field_type = (\<lambda>ty f. if ty = COT_base (FET_struct ''int_pair'') \<and> f = ''a'' then Some (COT_base FET_int) else
      if ty = COT_base (FET_struct ''int_pair'') \<and> f = ''b'' then Some (COT_base FET_int) else
      if ty = COT_base (FET_alias ''int_pair'') \<and> f = ''a'' then Some (COT_base FET_int) else
      if ty = COT_base (FET_alias ''int_pair'') \<and> f = ''b'' then Some (COT_base FET_int) else
      None),
    fragment_field_offset = (\<lambda>ty f. if ty = COT_base (FET_struct ''int_pair'') \<and> f = ''a'' then Some (0) else
      if ty = COT_base (FET_struct ''int_pair'') \<and> f = ''b'' then Some (4) else
      if ty = COT_base (FET_alias ''int_pair'') \<and> f = ''a'' then Some (0) else
      if ty = COT_base (FET_alias ''int_pair'') \<and> f = ''b'' then Some (4) else
      None)
  \<rparr>"

definition ProgramLayoutFragment :: c_layout_fragment where
  "ProgramLayoutFragment = LocalLayoutFragment"

consts program_variable_location :: "string \<Rightarrow> nat"
       program_variable_type :: "string \<Rightarrow> c_object_type"

definition program_variable_address :: "string \<Rightarrow> addr" where
  "program_variable_address x = int (Suc (program_variable_location x))"

definition ProgramCEnv :: c_env where
  "ProgramCEnv = \<lparr>
    cenv_ptr_size = 4,
    cenv_sizeof_struct_type = fragment_sizeof_struct_type ProgramLayoutFragment,
    cenv_sizeof_union_type = fragment_sizeof_union_type ProgramLayoutFragment,
    cenv_sizeof_enum_type = fragment_sizeof_enum_type ProgramLayoutFragment,
    cenv_sizeof_alias_type = fragment_sizeof_alias_type ProgramLayoutFragment,
    cenv_variable_address = program_variable_address,
    cenv_variable_type = program_variable_type,
    cenv_field_type = fragment_field_type ProgramLayoutFragment,
    cenv_field_address = field_address_lookup (fragment_field_offset ProgramLayoutFragment)
  \<rparr>"

lemma program_arch: "layout_matches CArch.Arch32.ptr_size ProgramCEnv"
  by (simp add: layout_matches_def CArch.Arch32.ptr_size_def ProgramCEnv_def)

lemma addr_of_LE_var_not_zero:
  "eval_addr_expr_with_env ProgramCEnv (RE_addr_of (LE_var x)) \<noteq> 0"
  by (simp add: ProgramCEnv_def program_variable_address_def)

lemmas program_layout_simps = ProgramCEnv_def ProgramLayoutFragment_def LocalLayoutFragment_def
  field_address_lookup_def sizeof_front_end_type_with_env_def field_type_with_env_def field_address_with_env_def

lemma sizeof_struct_int_pair:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_struct ''int_pair'') = 8"
  by (simp add: program_layout_simps)

lemma sizeof_alias_struct_tag_int_pair:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_alias ''int_pair'') = 8"
  by (simp add: program_layout_simps)

lemma field_address_alias_struct_tag_int_pair_int_pair_a:
  "field_address_with_env ProgramCEnv x (COT_base (FET_alias ''int_pair'')) ''a'' = x + 0"
  by (simp add: program_layout_simps)

lemma field_type_alias_struct_tag_int_pair_int_pair_a:
  "field_type_with_env ProgramCEnv (COT_base (FET_alias ''int_pair'')) ''a'' = (COT_base FET_int)"
  by (simp add: program_layout_simps)

lemma field_address_alias_struct_tag_int_pair_int_pair_b:
  "field_address_with_env ProgramCEnv x (COT_base (FET_alias ''int_pair'')) ''b'' = x + 4"
  by (simp add: program_layout_simps)

lemma field_type_alias_struct_tag_int_pair_int_pair_b:
  "field_type_with_env ProgramCEnv (COT_base (FET_alias ''int_pair'')) ''b'' = (COT_base FET_int)"
  by (simp add: program_layout_simps)

lemma sizeof_alias__5f__5f_uint128_5f_t:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_alias ''__uint128_t'') = 16"
  by (simp add: program_layout_simps)

lemma sizeof_alias__5f__5f_int128_5f_t:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_alias ''__int128_t'') = 16"
  by (simp add: program_layout_simps)

interpretation program_RecordLayoutint_pair: pos_int_pair_h_program.RecordLayoutint_pair ProgramCEnv
  by unfold_locales
    (simp_all add: layout_matches_def CArch.Arch32.ptr_size_def ProgramCEnv_def ProgramLayoutFragment_def LocalLayoutFragment_def
      field_address_lookup_def)

end
