theory CNotation_Constructor_Test imports "SimpleC_SL.CNotation" begin
ML \<open>
  val ctxt = @{context};
  fun check ty expected =
    let val sugar = the (Ctr_Sugar.ctr_sugar_of ctxt ty);
        val actual = map (fn Const (n,T) => (Long_Name.base_name n,T)
          | _ => error "Nonconstant datatype constructor") (#ctrs sugar);
        val wanted = expected
    in if actual = wanted then () else error ("Constructor owner/order/type changed: " ^ ty) end;
  val _ = check @{type_name front_end_type} [
    ("FET_struct", @{typ "string \<Rightarrow> front_end_type"}),
    ("FET_union", @{typ "string \<Rightarrow> front_end_type"}),
    ("FET_enum", @{typ "string \<Rightarrow> front_end_type"}),
    ("FET_alias", @{typ "string \<Rightarrow> front_end_type"}),
    ("FET_bool", @{typ "front_end_type"}),
    ("FET_int", @{typ "front_end_type"}),
    ("FET_char", @{typ "front_end_type"}),
    ("FET_int64", @{typ "front_end_type"}),
    ("FET_short", @{typ "front_end_type"}),
    ("FET_uint", @{typ "front_end_type"}),
    ("FET_uchar", @{typ "front_end_type"}),
    ("FET_uint64", @{typ "front_end_type"}),
    ("FET_int128", @{typ "front_end_type"}),
    ("FET_uint128", @{typ "front_end_type"}),
    ("FET_ushort", @{typ "front_end_type"}),
    ("FET_float", @{typ "front_end_type"}),
    ("FET_double", @{typ "front_end_type"}),
    ("FET_long_double", @{typ "front_end_type"}),
    ("FET_ptr", @{typ "front_end_type"})];
  val _ = check @{type_name rvalue_expr} [
    ("RE_const", @{typ "addr \<Rightarrow> front_end_type \<Rightarrow> rvalue_expr"}),
    ("RE_add_pi", @{typ "rvalue_expr \<Rightarrow> int \<Rightarrow> rvalue_expr"}),
    ("RE_sub_pi", @{typ "rvalue_expr \<Rightarrow> int \<Rightarrow> rvalue_expr"}),
    ("RE_addr_of", @{typ "lvalue_expr \<Rightarrow> rvalue_expr"})];
  val _ = check @{type_name lvalue_expr} [
    ("LE_var", @{typ "string \<Rightarrow> lvalue_expr"}),
    ("LE_arrow_field", @{typ "rvalue_expr \<Rightarrow> string \<Rightarrow> lvalue_expr"}),
    ("LE_array_subst", @{typ "lvalue_expr \<Rightarrow> int \<Rightarrow> lvalue_expr"}),
    ("LE_dot_field", @{typ "lvalue_expr \<Rightarrow> string \<Rightarrow> lvalue_expr"})];
  val _ = check @{type_name struct_or_union} [
    ("Struct", @{typ "struct_or_union"}),
    ("Union", @{typ "struct_or_union"})];
  val _ = check @{type_name c_object_type} [
    ("COT_base", @{typ "front_end_type \<Rightarrow> c_object_type"}),
    ("COT_array", @{typ "c_object_type \<Rightarrow> int \<Rightarrow> c_object_type"})];
  val _ = check @{type_name composite_definition} [
    ("Composite", @{typ "string \<Rightarrow> struct_or_union \<Rightarrow> (string \<times> front_end_type) list \<Rightarrow> composite_definition"})];
\<close>
end
