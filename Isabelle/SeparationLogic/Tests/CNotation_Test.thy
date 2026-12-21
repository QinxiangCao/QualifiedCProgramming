theory CNotation_Test
  imports "SimpleC_SL.CNotation"
begin

definition test_env32 :: c_env where
  "test_env32 = (emptyCEnvOfPtrSize 4) \<lparr>
    cenv_sizeof_struct_type := (\<lambda>_. Some 16),
    cenv_sizeof_union_type := (\<lambda>_. Some 24),
    cenv_sizeof_enum_type := (\<lambda>_. Some 4),
    cenv_sizeof_alias_type := (\<lambda>_. Some 16),
    cenv_variable_address := (\<lambda>_. 4096),
    cenv_variable_type := (\<lambda>_. COT_array (COT_array (COT_base FET_int) 3) 2),
    cenv_field_type := (\<lambda>ty f. Some (if f = ''matrix'' then
      COT_array (COT_array (COT_base FET_int) 3) 2 else ty)),
    cenv_field_address := (\<lambda>p _ _. Some (p + 8)) \<rparr>"
definition test_env64 :: c_env where
  "test_env64 = test_env32 \<lparr> cenv_ptr_size := 8,
    cenv_sizeof_struct_type := (\<lambda>_. Some 32), cenv_field_address := (\<lambda>p _ _. Some (p + 12)) \<rparr>"

interpretation env32: CEnv test_env32 .
interpretation env64: CEnv test_env64 .

lemma two_environments_same_syntax:
  "env32.eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const 100 (FET_struct ''Node'')) ''data'')) = 108"
  "env64.eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const 100 (FET_struct ''Node'')) ''data'')) = 112"
  "env32.sizeof_front_end_type (FET_struct ''Node'') = 16"
  "env64.sizeof_front_end_type (FET_struct ''Node'') = 32"
  "env32.sizeof_front_end_type FET_ptr = 4"
  "env64.sizeof_front_end_type FET_ptr = 8"
  by (simp_all add: sizeof_front_end_type_with_env_def field_address_with_env_def
      test_env32_def test_env64_def emptyCEnvOfPtrSize_def)

lemma array_nested_row_stride:
  "env32.eval_lvalue_expr (LE_array_subst (LE_array_subst (LE_var ''matrix'') 1) 2) = 4116"
  "env32.eval_addr_expr (RE_add_pi (RE_addr_of (LE_var ''matrix'')) 1) = 4120"
  "env64.eval_addr_expr (RE_sub_pi (RE_const 100 FET_ptr) 2) = 84"
  "env32.eval_addr_expr (RE_addr_of (LE_array_subst
    (LE_array_subst (LE_arrow_field (RE_const 100 (FET_union ''Choice'')) ''matrix'') 1) 2)) = 128"
  by (simp_all add: field_type_with_env_def field_address_with_env_def sizeof_c_object_type_with_env_def
      sizeof_c_object_type_with_env_opt_def eval_lvalue_expr_with_env_def eval_addr_expr_with_env_def
      test_env32_def test_env64_def emptyCEnvOfPtrSize_def)

lemma union_enum_alias_sizes:
  "env32.sizeof_front_end_type (FET_union ''Choice'') = 24"
  "env32.sizeof_front_end_type (FET_enum ''Tag'') = 4"
  "env32.sizeof_front_end_type (FET_alias ''NodeAlias'') = 16"
  by (simp_all add: sizeof_front_end_type_with_env_def test_env32_def)

lemma field_type_retains_array_layers:
  "env32.lvalue_expr_type (LE_arrow_field (RE_const 100 (FET_union ''Choice'')) ''matrix'') =
    (COT_array (COT_array (COT_base FET_int) 3) 2)"
  by (simp add: field_type_with_env_def lvalue_expr_type_with_env_def test_env32_def)

lemma same_address_different_types_not_equivalent:
  "\<not> env32.rvalue_expr_equiv (RE_const 100 FET_int) (RE_const 100 FET_char)"
  by (simp add: rvalue_expr_equiv_with_env_def rvalue_expr_type_with_env_def)

lemma no_global_nonzero_variable_law:
  "eval_addr_expr_with_env EmptyCEnv (RE_addr_of (LE_var ''zero'')) = 0"
  by (simp add: EmptyCEnv_def emptyCEnvOfPtrSize_def)

definition collapsed_fields_env :: c_env where
  "collapsed_fields_env = EmptyCEnv \<lparr>cenv_field_address := (\<lambda>_ _ _. Some 0)\<rparr>"
definition noninjective_env :: c_env where
  "noninjective_env = collapsed_fields_env \<lparr>cenv_field_type := (\<lambda>t _. Some t)\<rparr>"
lemma no_generic_field_address_inverse:
  "eval_addr_expr_with_env noninjective_env
    (RE_addr_of (LE_arrow_field (RE_const 0 FET_int) ''f'')) =
   eval_addr_expr_with_env noninjective_env
    (RE_addr_of (LE_arrow_field (RE_const 1 FET_int) ''f'')) \<and>
   RE_const 0 FET_int \<noteq> RE_const 1 FET_int"
  by (simp add: field_address_with_env_def noninjective_env_def collapsed_fields_env_def)

definition test_fragment_left :: c_layout_fragment where
  "test_fragment_left = EmptyCTypeLayoutFragment \<lparr>
    fragment_sizeof_struct_type := (\<lambda>n. if n = ''zero'' then Some 0 else None),
    fragment_field_offset := (\<lambda>ty f. if f = ''data'' then Some 4 else None) \<rparr>"
definition test_fragment_right :: c_layout_fragment where
  "test_fragment_right = EmptyCTypeLayoutFragment \<lparr>
    fragment_sizeof_struct_type := (\<lambda>_. Some 32),
    fragment_sizeof_union_type := (\<lambda>_. Some 16),
    fragment_sizeof_enum_type := (\<lambda>_. Some 4),
    fragment_sizeof_alias_type := (\<lambda>_. Some 32),
    fragment_field_type := (\<lambda>_ _. Some (COT_base FET_uint)),
    fragment_field_offset := (\<lambda>_ _. Some 12) \<rparr>"

lemma fragment_merge_all_six_fields:
  "fragment_sizeof_struct_type (MergeCTypeLayoutFragment test_fragment_left test_fragment_right) ''zero'' = Some 0"
  "fragment_sizeof_struct_type (MergeCTypeLayoutFragment test_fragment_left test_fragment_right) ''other'' = Some 32"
  "fragment_sizeof_union_type (MergeCTypeLayoutFragment test_fragment_left test_fragment_right) ''Choice'' = Some 16"
  "fragment_sizeof_enum_type (MergeCTypeLayoutFragment test_fragment_left test_fragment_right) ''Tag'' = Some 4"
  "fragment_sizeof_alias_type (MergeCTypeLayoutFragment test_fragment_left test_fragment_right) ''Alias'' = Some 32"
  "fragment_field_type (MergeCTypeLayoutFragment test_fragment_left test_fragment_right) ty f = Some (COT_base FET_uint)"
  "fragment_field_offset (MergeCTypeLayoutFragment test_fragment_left test_fragment_right) ty ''data'' = Some 4"
  "fragment_field_offset (MergeCTypeLayoutFragment test_fragment_left test_fragment_right) ty ''other'' = Some 12"
  by (simp_all add: MergeCTypeLayoutFragment_def test_fragment_left_def test_fragment_right_def EmptyCTypeLayoutFragment_def)

lemma missing_lookup_behaviour:
  "checked_sizeof 4 EmptyCEnv (FET_struct n) = None"
  "checked_field_type 4 EmptyCEnv ty f = None"
  "checked_field_address 4 EmptyCEnv p ty f = None"
  "field_address_lookup (\<lambda>_ _. None) p ty f = None"
  "field_address_lookup (\<lambda>_ _. Some 0) p ty f = Some p"
  "checked_eval_addr 4 EmptyCEnv (RE_addr_of (LE_dot_field
     (LE_arrow_field (RE_const p (FET_struct n)) f) g)) = None"
  "checked_eval_addr 4 EmptyCEnv (RE_add_pi (RE_const p (FET_alias n)) 1) = None"
  by (simp_all add: EmptyCEnv_def emptyCEnvOfPtrSize_def check_layout_def
      field_address_lookup_def eval_addr_expr_with_env_opt_def field_address_of_def index_address_def)

lemma total_lookup_defaults:
  "sizeof_front_end_type_with_env EmptyCEnv (FET_struct n) = 0"
  "field_type_with_env EmptyCEnv ty f = ty"
  "field_address_with_env EmptyCEnv p ty f = p"
  "eval_addr_expr_with_env EmptyCEnv (RE_add_pi (RE_const p (FET_alias n)) 1) = p"
  "field_address_with_env collapsed_fields_env p ty f = p"
  "sizeof_for_arch 8 test_env32 FET_ptr = 8"
  "field_address_for_arch 8 test_env32 p ty f = p"
  by (simp_all add: sizeof_front_end_type_with_env_def field_type_with_env_def field_address_with_env_def
      sizeof_for_arch_def field_address_for_arch_def check_layout_def layout_matches_def test_env32_def
      eval_addr_expr_with_env_def sizeof_c_object_type_with_env_def sizeof_c_object_type_with_env_opt_def
      collapsed_fields_env_def EmptyCEnv_def emptyCEnvOfPtrSize_def)

definition partial_fields_env :: c_env where
  "partial_fields_env = test_env32 \<lparr>cenv_field_address :=
     (\<lambda>p _ f. if f = ''first'' then Some (p+8) else None)\<rparr>"
lemma nested_field_fallback_keeps_inner_base:
  "eval_addr_expr_with_env partial_fields_env (RE_addr_of (LE_dot_field
     (LE_arrow_field (RE_const p (FET_struct ''Pair'')) ''first'') ''absent'')) = p+8"
  "checked_eval_addr 4 partial_fields_env (RE_addr_of (LE_dot_field
     (LE_arrow_field (RE_const p (FET_struct ''Pair'')) ''first'') ''absent'')) = None"
  by (simp_all add: partial_fields_env_def test_env32_def emptyCEnvOfPtrSize_def
      eval_addr_expr_with_env_def field_address_with_env_def field_type_with_env_def
      check_layout_def layout_matches_def eval_addr_expr_with_env_opt_def field_address_of_def
      rvalue_expr_type_with_env_opt_def)

lemma missing_field_type_rejects_a_present_offset:
  "checked_field_address 4 collapsed_fields_env 20 (COT_base FET_int) ''f'' = None"
  "checked_eval_addr 4 collapsed_fields_env (RE_addr_of
    (LE_arrow_field (RE_const 20 FET_int) ''f'')) = None"
  by (simp_all add: collapsed_fields_env_def EmptyCEnv_def emptyCEnvOfPtrSize_def
      check_layout_def rvalue_expr_type_with_env_opt_def)

lemma wrong_architecture_rejects_successful_raw_queries:
  "checked_sizeof 8 test_env32 FET_int = None"
  "checked_field_type 4 test_env64 ty f = None"
  "checked_field_address 8 test_env32 p ty f = None"
  "checked_eval_addr 8 test_env32 (RE_addr_of (LE_var x)) = None"
  "checked_eval_addr 4 test_env32 (RE_addr_of (LE_var x)) = Some 4096"
  by (simp_all add: check_layout_def rvalue_expr_type_with_env_opt_def layout_matches_def test_env32_def test_env64_def
      emptyCEnvOfPtrSize_def eval_addr_expr_with_env_opt_def)

context CEnv opening simplec_c_notation
begin
lemma generic_field_notation:
  "&(p # struct ''Node'' ->ₛ ''data'') = field_address p (COT_base (FET_struct ''Node'')) ''data''"
  by simp
lemma generic_union_notation:
  "&(p # union ''Choice'' ->ₛ ''value'') = field_address p (COT_base (FET_union ''Choice'')) ''value''"
  by simp
lemma generic_size_notation:
  "sizeof(struct ''Node'') = sizeof_struct_type ''Node''"
  "sizeof(union ''Choice'') = sizeof_union_type ''Choice''"
  "sizeof(''Alias'') = sizeof_alias_type ''Alias''"
  by (simp_all add: sizeof_front_end_type_with_env_def)
end

context
  fixes sizeof_front_end_type :: "front_end_type \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
begin
unbundle simplec_c_notation
ML \<open>
  fun reject source = case Exn.capture (Syntax.read_term @{context}) source of
    Exn.Exn _ => () | Exn.Res _ => error ("Same-typed free function impersonated CEnv: " ^ source);
  val _ = reject "sizeof(INT)";
  val _ = reject "&(p # INT ->ₛ ''field'')";
\<close>
end

text \<open>Minimal generated-program consumer: shared headers contribute only
  layout fragments; the program chooses the environment independently of Rules.\<close>
definition ProgramLayout :: c_layout_fragment where
  "ProgramLayout = MergeCTypeLayoutFragment test_fragment_left test_fragment_right"
definition ProgramCEnv :: c_env where
  "ProgramCEnv = \<lparr>
    cenv_ptr_size = 8,
    cenv_sizeof_struct_type = (fragment_sizeof_struct_type ProgramLayout),
    cenv_sizeof_union_type = (fragment_sizeof_union_type ProgramLayout),
    cenv_sizeof_enum_type = (fragment_sizeof_enum_type ProgramLayout),
    cenv_sizeof_alias_type = (fragment_sizeof_alias_type ProgramLayout),
    cenv_variable_address = (\<lambda>_. 4096),
    cenv_variable_type = (\<lambda>_. COT_base FET_int),
    cenv_field_type = (fragment_field_type ProgramLayout),
    cenv_field_address = field_address_lookup (fragment_field_offset ProgramLayout) \<rparr>"

interpretation program?: CEnv ProgramCEnv .
context includes simplec_c_notation
begin
lemma concrete_program_notation:
  "sizeof(PTR) = 8"
  "sizeof(struct ''other'') = 32"
  "sizeof(union ''Choice'') = 16"
  "&(p # union ''Choice'' ->ₛ ''data'') = (p + 4)"
  "&(''x'') = 4096"
  by (simp_all add: sizeof_front_end_type_with_env_def field_address_with_env_def
    ProgramCEnv_def ProgramLayout_def MergeCTypeLayoutFragment_def
    test_fragment_left_def test_fragment_right_def EmptyCTypeLayoutFragment_def
    field_address_lookup_def)
end

context
begin
interpretation selected?: CEnv "emptyCEnvOfPtrSize 4" .
context includes simplec_c_notation
begin
lemma local_program_notation_overrides_imported_environment:
  "sizeof(PTR) = 4"
  "&(''x'') = 0"
  by (simp_all add: sizeof_front_end_type_with_env_def emptyCEnvOfPtrSize_def)
end
end

context includes simplec_c_notation
begin
lemma local_program_selection_does_not_leak:
  "sizeof(PTR) = 8"
  by (simp add: sizeof_front_end_type_with_env_def ProgramCEnv_def)
end

text \<open>A generated proof opens its goal Operations locale. This also works
  when a prior RecordLayout interpretation has already interpreted the same
  environment globally; repeating a local interpretation can be redundant.\<close>
locale ReusedProgram = CEnv ProgramCEnv
context ReusedProgram opening simplec_c_notation
begin
lemma reopened_program_notation:
  "sizeof(PTR) = 8"
  "&(''x'') = 4096"
  by (simp_all add: sizeof_front_end_type_with_env_def ProgramCEnv_def)
end

end
