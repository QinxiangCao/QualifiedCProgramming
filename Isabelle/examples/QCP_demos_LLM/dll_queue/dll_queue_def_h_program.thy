theory dll_queue_def_h_program
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition LocalLayoutFragment :: c_layout_fragment where
  "LocalLayoutFragment = \<lparr>
    fragment_sizeof_struct_type = (\<lambda>n. if n = ''queue'' then Some 8 else
      if n = ''list'' then Some 12 else
      None),
    fragment_sizeof_union_type = (\<lambda>n. None),
    fragment_sizeof_enum_type = (\<lambda>n. None),
    fragment_sizeof_alias_type = (\<lambda>n. if n = ''queue'' then Some 8 else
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

locale RecordLayoutqueue = CEnv env
  for env :: c_env +
  assumes record_arch: "layout_matches CArch.Arch32.ptr_size env"
    and record_size_opt: "sizeof_front_end_type_with_env_opt env (FET_struct ''queue'') = Some 8"
    and field_type_opt_queue_head: "cenv_field_type env (COT_base (FET_struct ''queue'')) ''head'' = Some (COT_base FET_ptr)"
    and field_address_opt_queue_head: "\<And>x. cenv_field_address env x (COT_base (FET_struct ''queue'')) ''head'' = Some (x + 0)"
    and field_type_opt_queue_tail: "cenv_field_type env (COT_base (FET_struct ''queue'')) ''tail'' = Some (COT_base FET_ptr)"
    and field_address_opt_queue_tail: "\<And>x. cenv_field_address env x (COT_base (FET_struct ''queue'')) ''tail'' = Some (x + 4)"
begin
lemma record_size: "sizeof_for_arch CArch.Arch32.ptr_size env (FET_struct ''queue'') = 8"
  by (simp add: sizeof_for_arch_def check_layout_def record_arch record_size_opt[simplified])

lemma field_type_queue_head:
  "field_type_with_env env (COT_base (FET_struct ''queue'')) ''head'' = COT_base FET_ptr"
  by (simp add: field_type_with_env_def field_type_opt_queue_head)

lemma field_address_queue_head:
  "field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''queue'')) ''head'' = x + 0"
  by (simp add: field_address_for_arch_def check_layout_def record_arch field_address_opt_queue_head field_type_opt_queue_head)

lemma eval_addr_queue_head:
  "eval_addr_expr_with_env env (RE_addr_of (LE_arrow_field (RE_const x (FET_struct ''queue'')) ''head'')) = x + 0"
  by (simp add: field_address_with_env_def field_address_opt_queue_head field_type_opt_queue_head)

lemma field_type_queue_tail:
  "field_type_with_env env (COT_base (FET_struct ''queue'')) ''tail'' = COT_base FET_ptr"
  by (simp add: field_type_with_env_def field_type_opt_queue_tail)

lemma field_address_queue_tail:
  "field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''queue'')) ''tail'' = x + 4"
  by (simp add: field_address_for_arch_def check_layout_def record_arch field_address_opt_queue_tail field_type_opt_queue_tail)

lemma eval_addr_queue_tail:
  "eval_addr_expr_with_env env (RE_addr_of (LE_arrow_field (RE_const x (FET_struct ''queue'')) ''tail'')) = x + 4"
  by (simp add: field_address_with_env_def field_address_opt_queue_tail field_type_opt_queue_tail)

end

datatype (plugins del: "quickcheck") Recordqueue =
  make_record_queue (queue_head: "int") (queue_tail: "int")

definition zero_record_queue :: Recordqueue where
  "zero_record_queue = make_record_queue (0) (0)"

context
begin
interpretation storage: QCP32BE_Operations by unfold_locales

definition StructPaddingqueue :: "int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "StructPaddingqueue x = Interface.DerivedNamesSig.emp FunAssertion.SL.is_unit"

definition StructPredqueue :: "c_env \<Rightarrow> int \<Rightarrow> Recordqueue \<Rightarrow> FunAssertion.SL.model Model_L" where
  "StructPredqueue env x v = Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.store_ptr (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''queue'')) ''head'') (queue_head v)) (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.store_ptr (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''queue'')) ''tail'') (queue_tail v)) (StructPaddingqueue x))"

definition UndefStructPredqueue :: "c_env \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "UndefStructPredqueue env x = Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.undef_store_ptr (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''queue'')) ''head'')) (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.undef_store_ptr (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''queue'')) ''tail'')) (StructPaddingqueue x))"

end

locale StructqueueArray =
  fixes env :: c_env
begin
sublocale data: ArrayLib_Operations_Internal
  CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned
  FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
  CArch.BigEndian.bytes_eqm
  CArch.BigEndian.n_bytes_to_Z
  CArch.BigEndian.Z_to_n_bytes
  CArch.BigEndian.merge_n_bytes
  CArch.BigEndian.merge_short
  CArch.BigEndian.merge_int
  CArch.BigEndian.merge_int64
  8 "StructPredqueue env" "UndefStructPredqueue env"
  by unfold_locales

abbreviation full where "full \<equiv> data.full"
abbreviation missing_i where "missing_i \<equiv> data.missing_i"
abbreviation seg where "seg \<equiv> data.seg"
abbreviation full_shape where "full_shape \<equiv> data.full_shape"
abbreviation missing_i_shape where "missing_i_shape \<equiv> data.missing_i_shape"
abbreviation seg_shape where "seg_shape \<equiv> data.seg_shape"
abbreviation undef_full where "undef_full \<equiv> data.undef_full"
abbreviation undef_missing_i where "undef_missing_i \<equiv> data.undef_missing_i"
abbreviation undef_seg where "undef_seg \<equiv> data.undef_seg"
abbreviation mixed_full where "mixed_full \<equiv> data.mixed_full"
abbreviation mixed_missing_i where "mixed_missing_i \<equiv> data.mixed_missing_i"
abbreviation mixed_seg where "mixed_seg \<equiv> data.mixed_seg"
end

locale RecordLayoutlist = CEnv env
  for env :: c_env +
  assumes record_arch: "layout_matches CArch.Arch32.ptr_size env"
    and record_size_opt: "sizeof_front_end_type_with_env_opt env (FET_struct ''list'') = Some 12"
    and field_type_opt_list_data: "cenv_field_type env (COT_base (FET_struct ''list'')) ''data'' = Some (COT_base FET_int)"
    and field_address_opt_list_data: "\<And>x. cenv_field_address env x (COT_base (FET_struct ''list'')) ''data'' = Some (x + 0)"
    and field_type_opt_list_next: "cenv_field_type env (COT_base (FET_struct ''list'')) ''next'' = Some (COT_base FET_ptr)"
    and field_address_opt_list_next: "\<And>x. cenv_field_address env x (COT_base (FET_struct ''list'')) ''next'' = Some (x + 4)"
    and field_type_opt_list_prev: "cenv_field_type env (COT_base (FET_struct ''list'')) ''prev'' = Some (COT_base FET_ptr)"
    and field_address_opt_list_prev: "\<And>x. cenv_field_address env x (COT_base (FET_struct ''list'')) ''prev'' = Some (x + 8)"
begin
lemma record_size: "sizeof_for_arch CArch.Arch32.ptr_size env (FET_struct ''list'') = 12"
  by (simp add: sizeof_for_arch_def check_layout_def record_arch record_size_opt[simplified])

lemma field_type_list_data:
  "field_type_with_env env (COT_base (FET_struct ''list'')) ''data'' = COT_base FET_int"
  by (simp add: field_type_with_env_def field_type_opt_list_data)

lemma field_address_list_data:
  "field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''list'')) ''data'' = x + 0"
  by (simp add: field_address_for_arch_def check_layout_def record_arch field_address_opt_list_data field_type_opt_list_data)

lemma eval_addr_list_data:
  "eval_addr_expr_with_env env (RE_addr_of (LE_arrow_field (RE_const x (FET_struct ''list'')) ''data'')) = x + 0"
  by (simp add: field_address_with_env_def field_address_opt_list_data field_type_opt_list_data)

lemma field_type_list_next:
  "field_type_with_env env (COT_base (FET_struct ''list'')) ''next'' = COT_base FET_ptr"
  by (simp add: field_type_with_env_def field_type_opt_list_next)

lemma field_address_list_next:
  "field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''list'')) ''next'' = x + 4"
  by (simp add: field_address_for_arch_def check_layout_def record_arch field_address_opt_list_next field_type_opt_list_next)

lemma eval_addr_list_next:
  "eval_addr_expr_with_env env (RE_addr_of (LE_arrow_field (RE_const x (FET_struct ''list'')) ''next'')) = x + 4"
  by (simp add: field_address_with_env_def field_address_opt_list_next field_type_opt_list_next)

lemma field_type_list_prev:
  "field_type_with_env env (COT_base (FET_struct ''list'')) ''prev'' = COT_base FET_ptr"
  by (simp add: field_type_with_env_def field_type_opt_list_prev)

lemma field_address_list_prev:
  "field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''list'')) ''prev'' = x + 8"
  by (simp add: field_address_for_arch_def check_layout_def record_arch field_address_opt_list_prev field_type_opt_list_prev)

lemma eval_addr_list_prev:
  "eval_addr_expr_with_env env (RE_addr_of (LE_arrow_field (RE_const x (FET_struct ''list'')) ''prev'')) = x + 8"
  by (simp add: field_address_with_env_def field_address_opt_list_prev field_type_opt_list_prev)

end

datatype (plugins del: "quickcheck") Recordlist =
  make_record_list (list_data: "int") (list_next: "int") (list_prev: "int")

definition zero_record_list :: Recordlist where
  "zero_record_list = make_record_list (0) (0) (0)"

context
begin
interpretation storage: QCP32BE_Operations by unfold_locales

definition StructPaddinglist :: "int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "StructPaddinglist x = Interface.DerivedNamesSig.emp FunAssertion.SL.is_unit"

definition StructPredlist :: "c_env \<Rightarrow> int \<Rightarrow> Recordlist \<Rightarrow> FunAssertion.SL.model Model_L" where
  "StructPredlist env x v = Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.store_int (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''list'')) ''data'') (list_data v)) (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.store_ptr (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''list'')) ''next'') (list_next v)) (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.store_ptr (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''list'')) ''prev'') (list_prev v)) (StructPaddinglist x)))"

definition UndefStructPredlist :: "c_env \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "UndefStructPredlist env x = Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.undef_store_int (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''list'')) ''data'')) (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.undef_store_ptr (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''list'')) ''next'')) (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.undef_store_ptr (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''list'')) ''prev'')) (StructPaddinglist x)))"

end

locale StructlistArray =
  fixes env :: c_env
begin
sublocale data: ArrayLib_Operations_Internal
  CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned
  FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit
  CArch.BigEndian.bytes_eqm
  CArch.BigEndian.n_bytes_to_Z
  CArch.BigEndian.Z_to_n_bytes
  CArch.BigEndian.merge_n_bytes
  CArch.BigEndian.merge_short
  CArch.BigEndian.merge_int
  CArch.BigEndian.merge_int64
  12 "StructPredlist env" "UndefStructPredlist env"
  by unfold_locales

abbreviation full where "full \<equiv> data.full"
abbreviation missing_i where "missing_i \<equiv> data.missing_i"
abbreviation seg where "seg \<equiv> data.seg"
abbreviation full_shape where "full_shape \<equiv> data.full_shape"
abbreviation missing_i_shape where "missing_i_shape \<equiv> data.missing_i_shape"
abbreviation seg_shape where "seg_shape \<equiv> data.seg_shape"
abbreviation undef_full where "undef_full \<equiv> data.undef_full"
abbreviation undef_missing_i where "undef_missing_i \<equiv> data.undef_missing_i"
abbreviation undef_seg where "undef_seg \<equiv> data.undef_seg"
abbreviation mixed_full where "mixed_full \<equiv> data.mixed_full"
abbreviation mixed_missing_i where "mixed_missing_i \<equiv> data.mixed_missing_i"
abbreviation mixed_seg where "mixed_seg \<equiv> data.mixed_seg"
end

interpretation program_RecordLayoutqueue: dll_queue_def_h_program.RecordLayoutqueue ProgramCEnv
  by unfold_locales
    (simp_all add: layout_matches_def CArch.Arch32.ptr_size_def ProgramCEnv_def ProgramLayoutFragment_def LocalLayoutFragment_def
      field_address_lookup_def)

interpretation program_RecordLayoutlist: dll_queue_def_h_program.RecordLayoutlist ProgramCEnv
  by unfold_locales
    (simp_all add: layout_matches_def CArch.Arch32.ptr_size_def ProgramCEnv_def ProgramLayoutFragment_def LocalLayoutFragment_def
      field_address_lookup_def)

end
