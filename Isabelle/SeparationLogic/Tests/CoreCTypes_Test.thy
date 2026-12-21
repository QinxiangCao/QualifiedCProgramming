theory CoreCTypes_Test
  imports SimpleC_SL.CoreCTypes
begin

context includes SimpleCtypeNotations
begin

lemma function_signature_notation:
  "(fn (i32, *\<^sub>c cbool) void) =
    CT_function (CT_basic CT_void) [CT_basic (CT_int Signed I32), CT_pointer (CT_basic CT_bool)]"
  by simp

lemma no_parameter_function_notation:
  "(fn () void) = CT_function (CT_basic CT_void) []"
  by simp

lemma nested_pointer_array_notation:
  "(*\<^sub>c *\<^sub>c i32) = CT_pointer (CT_pointer (CT_basic (CT_int Signed I32)))"
  "(i32 .[2]\<^sub>c .[3]\<^sub>c) =
    CT_array (CT_array (CT_basic (CT_int Signed I32)) (Some 2)) (Some 3)"
  "(*\<^sub>c i32 .[10]\<^sub>c) = CT_pointer (CT_array (CT_basic (CT_int Signed I32)) (Some 10))"
  "(*\<^sub>c i32 .[2 * 3]\<^sub>c) =
    CT_pointer (CT_array (CT_basic (CT_int Signed I32)) (Some (2 * 3)))"
  by simp_all

lemma nested_function_notation:
  "(fn (i8, *\<^sub>c u16 .[4]\<^sub>c) *\<^sub>c fn (u32) u64) =
    CT_function (CT_pointer (CT_function (CT_basic (CT_int Unsigned I64))
      [CT_basic (CT_int Unsigned I32)]))
      [CT_basic (CT_int Signed I8), CT_pointer (CT_array (CT_basic (CT_int Unsigned I16)) (Some 4))]"
  "(fn (struct ''node'' .[8]\<^sub>c, *\<^sub>c union ''value'') enum ''tag'') =
    CT_function (CT_enum (CTN_named ''tag'') 0)
      [CT_array (CT_struct (CTN_named ''node'') 0) (Some 8),
       CT_pointer (CT_union (CTN_named ''value'') 0)]"
  by simp_all

lemma arrays_keep_optional_integer_length:
  "(i32 .[(-2)]\<^sub>c) = CT_array (CT_basic (CT_int Signed I32)) (Some (-2))"
  "(i32 .[]\<^sub>c) = CT_array (CT_basic (CT_int Signed I32)) None"
  by simp_all

lemma record_type_notation:
  "(struct ''node'') = CT_struct (CTN_named ''node'') 0"
  "(union ''cell'') = CT_union (CTN_named ''cell'') 0"
  "(enum ''kind'') = CT_enum (CTN_named ''kind'') 0"
  by simp_all

end

lemma named_and_unnamed_are_distinct:
  "\<not> FieldName_eqdec (CFN_named ''0'') (CFN_unnamed 0)"
  by (simp add: FieldName_eqdec_def)

lemma signatures_do_not_merge_by_arity:
  "\<not> SimpleCtype.eqb (CT_function (CT_basic CT_bool) [CT_alias ''x'' 0])
    (CT_function (CT_basic CT_bool) [CT_alias ''y'' 0])"
  by (simp add: SimpleCtype.eqb_def)

lemma extended_scalar_signatures:
  "int_width I128 = 128"
  "int_size_bytes I128 = 16"
  "min_int Signed I128 = - (2 ^ 127)"
  "max_int Unsigned I128 = 2 ^ 128 - 1"
  "\<not> SimpleCtype.eqb (CT_basic (CT_int Signed I128)) (CT_basic (CT_int Signed I64))"
  "\<not> SimpleCtype.eqb (CT_basic CT_float) (CT_basic CT_double)"
  "\<not> SimpleCtype.eqb (CT_basic CT_double) (CT_basic CT_long_double)"
  by (simp_all add: SimpleCtype.eqb_def)

lemma boolean_reflection_preserves_selected_branch:
  "FieldName.eqb_spec (CFN_unnamed 1) (CFN_unnamed 1)"
  "\<not> TypeName.eqb_spec (CTN_named ''x'') (CTN_named ''y'')"
  by (simp_all add: FieldName.eqb_spec_def FieldName.eqb_def TypeName.eqb_spec_def TypeName.eqb_def)

end
