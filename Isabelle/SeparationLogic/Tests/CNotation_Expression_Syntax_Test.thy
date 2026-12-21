theory CNotation_Expression_Syntax_Test imports "SimpleC_SL.CNotation" begin
ML \<open>val address_output_config = Config.get @{context} Adhoc_Overloading.show_variants;\<close>
context CEnv opening simplec_c_notation
begin
ML \<open>
  val ctxt = @{context};
  fun check surface expected =
    let val a = Syntax.read_term ctxt surface; val b = Syntax.read_term ctxt expected
    in if a aconv b then () else error ("Source expression syntax changed: " ^ surface) end;
  val tags = [    ("INT","FET_int"),
    ("BOOL","FET_bool"),
    ("CHAR","FET_char"),
    ("INT64","FET_int64"),
    ("SHORT","FET_short"),
    ("UINT","FET_uint"),
    ("UCHAR","FET_uchar"),
    ("UINT64","FET_uint64"),
    ("INT128","FET_int128"),
    ("UINT128","FET_uint128"),
    ("USHORT","FET_ushort"),
    ("FLOAT","FET_float"),
    ("DOUBLE","FET_double"),
    ("LONGDOUBLE","FET_long_double"),
    ("PTR","FET_ptr")];
  val _ = List.app (fn (tag,constructor) =>
    (check ("&(syntax_address # " ^ tag ^ " ->ₛ syntax_field)")
      ("eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const syntax_address " ^ constructor ^ ") syntax_field))");
     check ("&((syntax_address # " ^ tag ^ " + syntax_index) ->ₛ syntax_field)")
      ("eval_addr_expr (RE_addr_of (LE_arrow_field (RE_add_pi (RE_const syntax_address " ^ constructor ^ ") syntax_index) syntax_field))"))) tags;
  val _ = check "&(syntax_address # struct syntax_tag ->ₛ syntax_field)"
    "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const syntax_address (FET_struct syntax_tag)) syntax_field))";
  val _ = check "&(syntax_address # union syntax_tag ->ₛ syntax_field)"
    "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const syntax_address (FET_union syntax_tag)) syntax_field))";
  val _ = check "&(syntax_address # syntax_tag ->ₛ syntax_field)"
    "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const syntax_address (FET_alias syntax_tag)) syntax_field))";
  val _ = check "&((syntax_address # struct syntax_tag - syntax_index) ->ₛ syntax_field)"
    "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_sub_pi (RE_const syntax_address (FET_struct syntax_tag)) syntax_index) syntax_field))";
  val _ = check "&((syntax_address # syntax_tag - syntax_index) ->ₛ syntax_field)"
    "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_sub_pi (RE_const syntax_address (FET_alias syntax_tag)) syntax_index) syntax_field))";
  val _ = check "&(syntax_address # syntax_tag ->ₛ syntax_field[0+1])"
    "eval_addr_expr (RE_addr_of (LE_array_subst (LE_arrow_field (RE_const syntax_address (FET_alias syntax_tag)) syntax_field) (0+1)))";
  val _ = check "&(syntax_address # syntax_tag ->ₛ syntax_field .ₛ syntax_next)"
    "eval_addr_expr (RE_addr_of (LE_dot_field (LE_arrow_field (RE_const syntax_address (FET_alias syntax_tag)) syntax_field) syntax_next))";
  val _ = check "&(&(syntax_address # syntax_tag ->ₛ syntax_field) ->ₛ syntax_next)"
    "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of (LE_arrow_field (RE_const syntax_address (FET_alias syntax_tag)) syntax_field)) syntax_next))";
  val _ = check "&(((syntax_address+1)) # syntax_tag ->ₛ syntax_field)"
    "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (syntax_address+1) (FET_alias syntax_tag)) syntax_field))";
  val _ = case Exn.capture (Syntax.read_term ctxt) "&((1::int))" of
    Exn.Exn _ => () | Exn.Res _ => error "Address syntax accepted an integer as an lvalue";
  val addresses = List.tabulate (24, fn i => "''address_" ^ string_of_int i ^ "''");
  val many = "[" ^ commas (map (fn s => "&(" ^ s ^ ")") addresses) ^ "]";
  val explicit = "[" ^ commas (map (fn s =>
    "eval_addr_expr (RE_addr_of (LE_var " ^ s ^ "))") addresses) ^ "]";
  val actual = Timeout.apply (Time.fromSeconds 5) (Syntax.read_term ctxt) many;
  val expected = Syntax.read_term ctxt explicit;
  val _ = if actual aconv expected then () else error "Repeated address syntax changed its terms";
  val _ = if Term.exists_subterm (fn Const (c,_) => c = @{const_name CNotation.surface_lvalue}
      | _ => false) actual then error "Unresolved address syntax marker" else ();
  val _ = Thm.cterm_of ctxt actual;
\<close>
lemma string_binder:
  "\<forall>s::string. &(s) = eval_addr_expr (RE_addr_of (LE_var s))" by simp
lemma lvalue_binder:
  "\<forall>x::lvalue_expr. &(x) = eval_addr_expr (RE_addr_of x)" by simp
lemma inferred_string_binder:
  "(\<lambda>s. &(s)) = (\<lambda>s::string. eval_addr_expr (RE_addr_of (LE_var s)))"
  by (rule refl)
lemma inferred_lvalue_binder:
  "(\<lambda>x. &(x)) = (\<lambda>x::lvalue_expr. eval_addr_expr (RE_addr_of x))"
  by (rule refl)
end
ML \<open>
  val _ = if Config.get @{context} Adhoc_Overloading.show_variants = address_output_config
    then () else error "Address notation changed output configuration";
  val _ = if String.isSubstring "surface_lvalue" (Syntax.string_of_term @{context} @{term LE_var})
    then error "Address operand marker leaked into ordinary output" else ();
\<close>
end
