theory dll_queue_c_program
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "dll_queue_def_h_program"
begin

definition LocalLayoutFragment :: c_layout_fragment where
  "LocalLayoutFragment = \<lparr>
    fragment_sizeof_struct_type = (\<lambda>n. if n = ''queue'' then Some 8 else
      if n = ''list'' then Some 12 else
      None),
    fragment_sizeof_union_type = (\<lambda>n. None),
    fragment_sizeof_enum_type = (\<lambda>n. None),
    fragment_sizeof_alias_type = (\<lambda>n. if n = ''__uint128_t'' then Some 16 else
      if n = ''__int128_t'' then Some 16 else
      if n = ''queue'' then Some 8 else
      if n = ''list'' then Some 12 else
      None),
    fragment_field_type = (\<lambda>ty f. if ty = COT_base (FET_struct ''queue'') \<and> f = ''head'' then Some (COT_base FET_ptr) else
      if ty = COT_base (FET_struct ''queue'') \<and> f = ''tail'' then Some (COT_base FET_ptr) else
      if ty = COT_base (FET_alias ''queue'') \<and> f = ''head'' then Some (COT_base FET_ptr) else
      if ty = COT_base (FET_alias ''queue'') \<and> f = ''tail'' then Some (COT_base FET_ptr) else
      if ty = COT_base (FET_struct ''list'') \<and> f = ''data'' then Some (COT_base FET_int) else
      if ty = COT_base (FET_struct ''list'') \<and> f = ''next'' then Some (COT_base FET_ptr) else
      if ty = COT_base (FET_struct ''list'') \<and> f = ''prev'' then Some (COT_base FET_ptr) else
      if ty = COT_base (FET_alias ''list'') \<and> f = ''data'' then Some (COT_base FET_int) else
      if ty = COT_base (FET_alias ''list'') \<and> f = ''next'' then Some (COT_base FET_ptr) else
      if ty = COT_base (FET_alias ''list'') \<and> f = ''prev'' then Some (COT_base FET_ptr) else
      None),
    fragment_field_offset = (\<lambda>ty f. if ty = COT_base (FET_struct ''queue'') \<and> f = ''head'' then Some (0) else
      if ty = COT_base (FET_struct ''queue'') \<and> f = ''tail'' then Some (4) else
      if ty = COT_base (FET_alias ''queue'') \<and> f = ''head'' then Some (0) else
      if ty = COT_base (FET_alias ''queue'') \<and> f = ''tail'' then Some (4) else
      if ty = COT_base (FET_struct ''list'') \<and> f = ''data'' then Some (0) else
      if ty = COT_base (FET_struct ''list'') \<and> f = ''next'' then Some (4) else
      if ty = COT_base (FET_struct ''list'') \<and> f = ''prev'' then Some (8) else
      if ty = COT_base (FET_alias ''list'') \<and> f = ''data'' then Some (0) else
      if ty = COT_base (FET_alias ''list'') \<and> f = ''next'' then Some (4) else
      if ty = COT_base (FET_alias ''list'') \<and> f = ''prev'' then Some (8) else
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

lemma sizeof_struct_queue:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_struct ''queue'') = 8"
  by (simp add: program_layout_simps)

lemma sizeof_alias_struct_tag_queue:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_alias ''queue'') = 8"
  by (simp add: program_layout_simps)

lemma field_address_alias_struct_tag_queue_queue_head:
  "field_address_with_env ProgramCEnv x (COT_base (FET_alias ''queue'')) ''head'' = x + 0"
  by (simp add: program_layout_simps)

lemma field_type_alias_struct_tag_queue_queue_head:
  "field_type_with_env ProgramCEnv (COT_base (FET_alias ''queue'')) ''head'' = (COT_base FET_ptr)"
  by (simp add: program_layout_simps)

lemma field_address_alias_struct_tag_queue_queue_tail:
  "field_address_with_env ProgramCEnv x (COT_base (FET_alias ''queue'')) ''tail'' = x + 4"
  by (simp add: program_layout_simps)

lemma field_type_alias_struct_tag_queue_queue_tail:
  "field_type_with_env ProgramCEnv (COT_base (FET_alias ''queue'')) ''tail'' = (COT_base FET_ptr)"
  by (simp add: program_layout_simps)

lemma sizeof_struct_list:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_struct ''list'') = 12"
  by (simp add: program_layout_simps)

lemma sizeof_alias_struct_tag_list:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_alias ''list'') = 12"
  by (simp add: program_layout_simps)

lemma field_address_alias_struct_tag_list_list_data:
  "field_address_with_env ProgramCEnv x (COT_base (FET_alias ''list'')) ''data'' = x + 0"
  by (simp add: program_layout_simps)

lemma field_type_alias_struct_tag_list_list_data:
  "field_type_with_env ProgramCEnv (COT_base (FET_alias ''list'')) ''data'' = (COT_base FET_int)"
  by (simp add: program_layout_simps)

lemma field_address_alias_struct_tag_list_list_next:
  "field_address_with_env ProgramCEnv x (COT_base (FET_alias ''list'')) ''next'' = x + 4"
  by (simp add: program_layout_simps)

lemma field_type_alias_struct_tag_list_list_next:
  "field_type_with_env ProgramCEnv (COT_base (FET_alias ''list'')) ''next'' = (COT_base FET_ptr)"
  by (simp add: program_layout_simps)

lemma field_address_alias_struct_tag_list_list_prev:
  "field_address_with_env ProgramCEnv x (COT_base (FET_alias ''list'')) ''prev'' = x + 8"
  by (simp add: program_layout_simps)

lemma field_type_alias_struct_tag_list_list_prev:
  "field_type_with_env ProgramCEnv (COT_base (FET_alias ''list'')) ''prev'' = (COT_base FET_ptr)"
  by (simp add: program_layout_simps)

lemma sizeof_alias__5f__5f_uint128_5f_t:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_alias ''__uint128_t'') = 16"
  by (simp add: program_layout_simps)

lemma sizeof_alias__5f__5f_int128_5f_t:
  "sizeof_front_end_type_with_env ProgramCEnv (FET_alias ''__int128_t'') = 16"
  by (simp add: program_layout_simps)

interpretation program_RecordLayoutqueue: dll_queue_def_h_program.RecordLayoutqueue ProgramCEnv
  by unfold_locales
    (simp_all add: layout_matches_def CArch.Arch32.ptr_size_def ProgramCEnv_def ProgramLayoutFragment_def LocalLayoutFragment_def
      field_address_lookup_def)

interpretation program_RecordLayoutlist: dll_queue_def_h_program.RecordLayoutlist ProgramCEnv
  by unfold_locales
    (simp_all add: layout_matches_def CArch.Arch32.ptr_size_def ProgramCEnv_def ProgramLayoutFragment_def LocalLayoutFragment_def
      field_address_lookup_def)

end
