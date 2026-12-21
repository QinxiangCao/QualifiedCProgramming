theory swap_simple3_h_program
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

definition LocalLayoutFragment :: c_layout_fragment where
  "LocalLayoutFragment = \<lparr>
    fragment_sizeof_struct_type = (\<lambda>n. if n = ''int_pair'' then Some 8 else
      None),
    fragment_sizeof_union_type = (\<lambda>n. None),
    fragment_sizeof_enum_type = (\<lambda>n. None),
    fragment_sizeof_alias_type = (\<lambda>n. if n = ''int_pair'' then Some 8 else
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

locale RecordLayoutint_pair = CEnv env
  for env :: c_env +
  assumes record_arch: "layout_matches CArch.Arch32.ptr_size env"
    and record_size_opt: "sizeof_front_end_type_with_env_opt env (FET_struct ''int_pair'') = Some 8"
    and field_type_opt_int_pair_a: "cenv_field_type env (COT_base (FET_struct ''int_pair'')) ''a'' = Some (COT_base FET_int)"
    and field_address_opt_int_pair_a: "\<And>x. cenv_field_address env x (COT_base (FET_struct ''int_pair'')) ''a'' = Some (x + 0)"
    and field_type_opt_int_pair_b: "cenv_field_type env (COT_base (FET_struct ''int_pair'')) ''b'' = Some (COT_base FET_int)"
    and field_address_opt_int_pair_b: "\<And>x. cenv_field_address env x (COT_base (FET_struct ''int_pair'')) ''b'' = Some (x + 4)"
begin
lemma record_size: "sizeof_for_arch CArch.Arch32.ptr_size env (FET_struct ''int_pair'') = 8"
  by (simp add: sizeof_for_arch_def check_layout_def record_arch record_size_opt[simplified])

lemma field_type_int_pair_a:
  "field_type_with_env env (COT_base (FET_struct ''int_pair'')) ''a'' = COT_base FET_int"
  by (simp add: field_type_with_env_def field_type_opt_int_pair_a)

lemma field_address_int_pair_a:
  "field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''int_pair'')) ''a'' = x + 0"
  by (simp add: field_address_for_arch_def check_layout_def record_arch field_address_opt_int_pair_a field_type_opt_int_pair_a)

lemma eval_addr_int_pair_a:
  "eval_addr_expr_with_env env (RE_addr_of (LE_arrow_field (RE_const x (FET_struct ''int_pair'')) ''a'')) = x + 0"
  by (simp add: field_address_with_env_def field_address_opt_int_pair_a field_type_opt_int_pair_a)

lemma field_type_int_pair_b:
  "field_type_with_env env (COT_base (FET_struct ''int_pair'')) ''b'' = COT_base FET_int"
  by (simp add: field_type_with_env_def field_type_opt_int_pair_b)

lemma field_address_int_pair_b:
  "field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''int_pair'')) ''b'' = x + 4"
  by (simp add: field_address_for_arch_def check_layout_def record_arch field_address_opt_int_pair_b field_type_opt_int_pair_b)

lemma eval_addr_int_pair_b:
  "eval_addr_expr_with_env env (RE_addr_of (LE_arrow_field (RE_const x (FET_struct ''int_pair'')) ''b'')) = x + 4"
  by (simp add: field_address_with_env_def field_address_opt_int_pair_b field_type_opt_int_pair_b)

end

datatype (plugins del: "quickcheck") Recordint_pair =
  make_record_int_pair (int_pair_a: "int") (int_pair_b: "int")

definition zero_record_int_pair :: Recordint_pair where
  "zero_record_int_pair = make_record_int_pair (0) (0)"

context
begin
interpretation storage: QCP32BE_Operations by unfold_locales

definition StructPaddingint_pair :: "int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "StructPaddingint_pair x = Interface.DerivedNamesSig.emp FunAssertion.SL.is_unit"

definition StructPredint_pair :: "c_env \<Rightarrow> int \<Rightarrow> Recordint_pair \<Rightarrow> FunAssertion.SL.model Model_L" where
  "StructPredint_pair env x v = Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.store_int (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''int_pair'')) ''a'') (int_pair_a v)) (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.store_int (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''int_pair'')) ''b'') (int_pair_b v)) (StructPaddingint_pair x))"

definition UndefStructPredint_pair :: "c_env \<Rightarrow> int \<Rightarrow> FunAssertion.SL.model Model_L" where
  "UndefStructPredint_pair env x = Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.undef_store_int (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''int_pair'')) ''a'')) (Interface.DerivedNamesSig.sepcon FunAssertion.SL.join (storage.undef_store_int (field_address_for_arch CArch.Arch32.ptr_size env x (COT_base (FET_struct ''int_pair'')) ''b'')) (StructPaddingint_pair x))"

end

locale Structint_pairArray =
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
  8 "StructPredint_pair env" "UndefStructPredint_pair env"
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

interpretation program_RecordLayoutint_pair: swap_simple3_h_program.RecordLayoutint_pair ProgramCEnv
  by unfold_locales
    (simp_all add: layout_matches_def CArch.Arch32.ptr_size_def ProgramCEnv_def ProgramLayoutFragment_def LocalLayoutFragment_def
      field_address_lookup_def)

end
