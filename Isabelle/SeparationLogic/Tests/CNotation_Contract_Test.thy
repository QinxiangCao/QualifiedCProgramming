theory CNotation_Contract_Test
  imports "SimpleC_SL.CNotation"
begin

unbundle proper_relation_syntax

context CEnv
begin
ML \<open>
  val ctxt = @{context};
  val thy = Proof_Context.theory_of ctxt;
  val contracts = [
    ("eval_addr_expr_spec", @{prop "eval_addr_expr r = eval_addr_expr_with_layout sizeof_c_object_type
     variable_address variable_type field_type field_address r"}),
    ("eval_addr_expr_const", @{prop "eval_addr_expr (RE_const p ty) = p"}),
    ("eval_addr_expr_add_pi", @{prop "eval_addr_expr (RE_add_pi p i) = eval_addr_expr p + i * sizeof_c_object_type (rvalue_expr_type p)"}),
    ("eval_addr_expr_sub_pi", @{prop "eval_addr_expr (RE_sub_pi p i) = eval_addr_expr p - i * sizeof_c_object_type (rvalue_expr_type p)"}),
    ("eval_addr_expr_addr_of", @{prop "eval_addr_expr (RE_addr_of p) = eval_lvalue_expr p"}),
    ("eval_lvalue_expr_var", @{prop "eval_lvalue_expr (LE_var x) = (variable_address x)"}),
    ("eval_lvalue_expr_arrow_field", @{prop "eval_lvalue_expr (LE_arrow_field p f) = field_address (eval_addr_expr p) (rvalue_expr_type p) f"}),
    ("eval_lvalue_expr_array_subst", @{prop "eval_lvalue_expr (LE_array_subst p i) = eval_lvalue_expr p + i * sizeof_c_object_type (array_element_type (lvalue_expr_type p))"}),
    ("eval_lvalue_expr_dot_field", @{prop "eval_lvalue_expr (LE_dot_field p f) = field_address (eval_lvalue_expr p) (lvalue_expr_type p) f"}),
    ("rvalue_expr_equiv_equiv", @{prop "(\<forall>x. rvalue_expr_equiv x x) \<and>
    (\<forall>x y. rvalue_expr_equiv x y \<longrightarrow> rvalue_expr_equiv y x) \<and>
    (\<forall>x y z. rvalue_expr_equiv x y \<longrightarrow> rvalue_expr_equiv y z \<longrightarrow> rvalue_expr_equiv x z)"}),
    ("lvalue_expr_equiv_equiv", @{prop "(\<forall>x. lvalue_expr_equiv x x) \<and>
    (\<forall>x y. lvalue_expr_equiv x y \<longrightarrow> lvalue_expr_equiv y x) \<and>
    (\<forall>x y z. lvalue_expr_equiv x y \<longrightarrow> lvalue_expr_equiv y z \<longrightarrow> lvalue_expr_equiv x z)"}),
    ("eval_addr_expr_congr", @{prop "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r (=)) eval_addr_expr"}),
    ("LE_arrow_field_congr", @{prop "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r lvalue_expr_equiv)) LE_arrow_field"}),
    ("LE_array_subst_congr", @{prop "Proper (lvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r lvalue_expr_equiv)) LE_array_subst"}),
    ("LE_dot_field_congr", @{prop "Proper (lvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r lvalue_expr_equiv)) LE_dot_field"}),
    ("RE_add_pi_congr", @{prop "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r rvalue_expr_equiv)) RE_add_pi"}),
    ("RE_sub_pi_congr", @{prop "Proper (rvalue_expr_equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r rvalue_expr_equiv)) RE_sub_pi"}),
    ("RE_addr_of_congr", @{prop "Proper (lvalue_expr_equiv \<Rightarrow>\<^sub>r rvalue_expr_equiv) RE_addr_of"}),
    ("sizeof_bool", @{prop "sizeof_front_end_type FET_bool = 1"}),
    ("sizeof_int", @{prop "sizeof_front_end_type FET_int = 4"}),
    ("sizeof_char", @{prop "sizeof_front_end_type FET_char = 1"}),
    ("sizeof_int64", @{prop "sizeof_front_end_type FET_int64 = 8"}),
    ("sizeof_short", @{prop "sizeof_front_end_type FET_short = 2"}),
    ("sizeof_uint", @{prop "sizeof_front_end_type FET_uint = 4"}),
    ("sizeof_uchar", @{prop "sizeof_front_end_type FET_uchar = 1"}),
    ("sizeof_uint64", @{prop "sizeof_front_end_type FET_uint64 = 8"}),
    ("sizeof_int128", @{prop "sizeof_front_end_type FET_int128 = 16"}),
    ("sizeof_uint128", @{prop "sizeof_front_end_type FET_uint128 = 16"}),
    ("sizeof_ushort", @{prop "sizeof_front_end_type FET_ushort = 2"}),
    ("sizeof_float", @{prop "sizeof_front_end_type FET_float = 4"}),
    ("sizeof_double", @{prop "sizeof_front_end_type FET_double = 8"}),
    ("sizeof_long_double", @{prop "sizeof_front_end_type FET_long_double = 16"}),
    ("sizeof_ptr", @{prop "sizeof_front_end_type FET_ptr = (cenv_ptr_size env)"}),
    ("eval_addr", @{prop "eval_addr_expr r = x \<Longrightarrow> eval_addr_expr (RE_const x ty) = eval_addr_expr r"}),
    ("addr_of_array_subst", @{prop "eval_addr_expr (RE_addr_of (LE_array_subst l i)) =
    eval_addr_expr (RE_addr_of l) + i * sizeof_c_object_type (array_element_type (lvalue_expr_type l))"}),
    ("addr_of_array_subst'", @{prop "eval_addr_expr (RE_addr_of l) = x \<Longrightarrow> lvalue_expr_type l = ty \<Longrightarrow> sizeof_c_object_type (array_element_type ty) = n \<Longrightarrow> eval_addr_expr (RE_addr_of (LE_array_subst l i)) = (x + n * i)"}),
    ("const_array_pi", @{prop "eval_addr_expr (RE_add_pi (RE_const p ty) i) =
    p + i * sizeof_front_end_type ty"}),
    ("const_array_pi'", @{prop "sizeof_front_end_type ty = n \<Longrightarrow>
   eval_addr_expr (RE_add_pi (RE_const p ty) i) = (p + n * i)"}),
    ("addr_of_arrow_field", @{prop "eval_addr_expr (RE_addr_of (LE_dot_field l f)) =
    eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of l) f))"}),
    ("RE_add_pi_inv_l", @{prop "RE_add_pi x i = RE_add_pi y i \<Longrightarrow> x = y"}),
    ("RE_add_pi_inv_r", @{prop "RE_add_pi x a = RE_add_pi x b \<Longrightarrow> a = b"}),
    ("RE_sub_pi_inv_l", @{prop "RE_sub_pi x i = RE_sub_pi y i \<Longrightarrow> x = y"}),
    ("RE_sub_pi_inv_r", @{prop "RE_sub_pi x a = RE_sub_pi x b \<Longrightarrow> a = b"}),
    ("const_array_simpl_alias_rule", @{prop "sizeof_front_end_type (FET_alias name) = sz \<Longrightarrow> eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const (p + i * sz) (FET_alias name)) f)) =
   eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_add_pi (RE_const p (FET_alias name)) i) f))"}),
    ("const_array_simpl_alias_rule'", @{prop "sizeof_front_end_type (FET_alias name) = sz \<Longrightarrow> eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const (p + sz * i) (FET_alias name)) f)) =
   eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_add_pi (RE_const p (FET_alias name)) i) f))"})
];
  (* Locale facts contain both a fixed env and schematic theorem arguments.
     Rename only fixed parameters to fresh schematics, without requiring the
     all-fixed/all-schematic preconditions of Logic.varify/unvarify_global. *)
  fun schematic t =
    let val index = Term.maxidx_of_term t + 1
    in Term.map_aterms (fn Free (name,T) => Var ((name,index),T) | a => a) t end;
  fun check (name, expected) =
    let val th = Proof_Context.get_thm ctxt name;
        val wanted = schematic expected;
        val actual = schematic (Thm.prop_of th)
    in if Pattern.matches thy (wanted, actual) andalso Pattern.matches thy (actual, wanted)
       then th
       else error ("CEnv theorem signature differs from the mapped Rocq proposition: " ^ name)
    end;
  val checked_contracts = map check contracts;
  val _ = if null (Thm_Deps.all_oracles checked_contracts) then ()
    else error "CEnv contract theorem depends on an oracle";
\<close>
end

ML \<open>
  val thy = @{theory};
  val _ = if can (Global_Theory.get_thm thy) "CNotation.fixed_source_contract"
    then error "Legacy global layout axiom returned" else ();
  val _ = if Sign.declared_const thy "CNotation.eval_addr_expr"
    then error "Legacy global evaluator returned" else ();
  val _ = List.app (fn name => if can (Global_Theory.get_thm thy) name
    then error ("Invalid generic address law returned: " ^ name) else ())
    ["CNotation.addr_of_arrow_field_inv", "CNotation.addr_of_LE_var_not_zero",
     "CNotation.CEnv.addr_of_arrow_field_inv", "CNotation.CEnv.addr_of_LE_var_not_zero"];
\<close>

ML \<open>
  val typed_public_terms = [
    ("NULL", @{term "(NULL :: addr)"}),
    ("FET_struct", @{term "(FET_struct :: string \<Rightarrow> front_end_type)"}),
    ("FET_union", @{term "(FET_union :: string \<Rightarrow> front_end_type)"}),
    ("FET_enum", @{term "(FET_enum :: string \<Rightarrow> front_end_type)"}),
    ("FET_alias", @{term "(FET_alias :: string \<Rightarrow> front_end_type)"}),
    ("FET_bool", @{term "(FET_bool :: front_end_type)"}),
    ("FET_int", @{term "(FET_int :: front_end_type)"}),
    ("FET_char", @{term "(FET_char :: front_end_type)"}),
    ("FET_int64", @{term "(FET_int64 :: front_end_type)"}),
    ("FET_short", @{term "(FET_short :: front_end_type)"}),
    ("FET_uint", @{term "(FET_uint :: front_end_type)"}),
    ("FET_uchar", @{term "(FET_uchar :: front_end_type)"}),
    ("FET_uint64", @{term "(FET_uint64 :: front_end_type)"}),
    ("FET_int128", @{term "(FET_int128 :: front_end_type)"}),
    ("FET_uint128", @{term "(FET_uint128 :: front_end_type)"}),
    ("FET_ushort", @{term "(FET_ushort :: front_end_type)"}),
    ("FET_float", @{term "(FET_float :: front_end_type)"}),
    ("FET_double", @{term "(FET_double :: front_end_type)"}),
    ("FET_long_double", @{term "(FET_long_double :: front_end_type)"}),
    ("FET_ptr", @{term "(FET_ptr :: front_end_type)"}),
    ("RE_const", @{term "(RE_const :: addr \<Rightarrow> front_end_type \<Rightarrow> rvalue_expr)"}),
    ("RE_add_pi", @{term "(RE_add_pi :: rvalue_expr \<Rightarrow> int \<Rightarrow> rvalue_expr)"}),
    ("RE_sub_pi", @{term "(RE_sub_pi :: rvalue_expr \<Rightarrow> int \<Rightarrow> rvalue_expr)"}),
    ("RE_addr_of", @{term "(RE_addr_of :: lvalue_expr \<Rightarrow> rvalue_expr)"}),
    ("LE_var", @{term "(LE_var :: string \<Rightarrow> lvalue_expr)"}),
    ("LE_arrow_field", @{term "(LE_arrow_field :: rvalue_expr \<Rightarrow> string \<Rightarrow> lvalue_expr)"}),
    ("LE_array_subst", @{term "(LE_array_subst :: lvalue_expr \<Rightarrow> int \<Rightarrow> lvalue_expr)"}),
    ("LE_dot_field", @{term "(LE_dot_field :: lvalue_expr \<Rightarrow> string \<Rightarrow> lvalue_expr)"}),
    ("COT_base", @{term "(COT_base :: front_end_type \<Rightarrow> c_object_type)"}),
    ("COT_array", @{term "(COT_array :: c_object_type \<Rightarrow> int \<Rightarrow> c_object_type)"}),
    ("array_element_type", @{term "(array_element_type :: c_object_type \<Rightarrow> c_object_type)"}),
    ("rvalue_expr_type_with_layout_opt", @{term "(rvalue_expr_type_with_layout_opt :: (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option) \<Rightarrow>
   rvalue_expr \<Rightarrow> c_object_type option)"}),
    ("lvalue_expr_type_with_layout_opt", @{term "(lvalue_expr_type_with_layout_opt :: (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option) \<Rightarrow>
   lvalue_expr \<Rightarrow> c_object_type option)"}),
    ("sizeof_c_object_type_with_layout", @{term "(sizeof_c_object_type_with_layout :: (front_end_type \<Rightarrow> int option) \<Rightarrow> c_object_type \<Rightarrow> int option)"}),
    ("eval_addr_expr_with_layout_opt", @{term "(eval_addr_expr_with_layout_opt :: (front_end_type \<Rightarrow> int option) \<Rightarrow> (string \<Rightarrow> addr) \<Rightarrow>
   (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option) \<Rightarrow>
   (addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option) \<Rightarrow>
   rvalue_expr \<Rightarrow> addr option)"}),
    ("eval_lvalue_expr_with_layout_opt", @{term "(eval_lvalue_expr_with_layout_opt :: (front_end_type \<Rightarrow> int option) \<Rightarrow> (string \<Rightarrow> addr) \<Rightarrow>
   (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option) \<Rightarrow>
   (addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option) \<Rightarrow>
   lvalue_expr \<Rightarrow> addr option)"}),
    ("rvalue_expr_type_with_layout", @{term "(rvalue_expr_type_with_layout :: (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type) \<Rightarrow>
   rvalue_expr \<Rightarrow> c_object_type)"}),
    ("lvalue_expr_type_with_layout", @{term "(lvalue_expr_type_with_layout :: (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type) \<Rightarrow>
   lvalue_expr \<Rightarrow> c_object_type)"}),
    ("eval_addr_expr_with_layout", @{term "(eval_addr_expr_with_layout :: (c_object_type \<Rightarrow> int) \<Rightarrow> (string \<Rightarrow> addr) \<Rightarrow>
   (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type) \<Rightarrow>
   (addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr) \<Rightarrow>
   rvalue_expr \<Rightarrow> addr)"}),
    ("eval_lvalue_expr_with_layout", @{term "(eval_lvalue_expr_with_layout :: (c_object_type \<Rightarrow> int) \<Rightarrow> (string \<Rightarrow> addr) \<Rightarrow>
   (string \<Rightarrow> c_object_type) \<Rightarrow>
   (c_object_type \<Rightarrow> string \<Rightarrow> c_object_type) \<Rightarrow>
   (addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr) \<Rightarrow>
   lvalue_expr \<Rightarrow> addr)"}),
    ("CEnv.cenv_ptr_size", @{term "(cenv_ptr_size :: c_env \<Rightarrow> int)"}),
    ("CEnv.sizeof_struct_type", @{term "(cenv_sizeof_struct_type :: c_env \<Rightarrow> string \<Rightarrow> int option)"}),
    ("CEnv.sizeof_union_type", @{term "(cenv_sizeof_union_type :: c_env \<Rightarrow> string \<Rightarrow> int option)"}),
    ("CEnv.sizeof_enum_type", @{term "(cenv_sizeof_enum_type :: c_env \<Rightarrow> string \<Rightarrow> int option)"}),
    ("CEnv.sizeof_alias_type", @{term "(cenv_sizeof_alias_type :: c_env \<Rightarrow> string \<Rightarrow> int option)"}),
    ("CEnv.variable_address", @{term "(cenv_variable_address :: c_env \<Rightarrow> string \<Rightarrow> addr)"}),
    ("CEnv.variable_type", @{term "(cenv_variable_type :: c_env \<Rightarrow> string \<Rightarrow> c_object_type)"}),
    ("CEnv.field_type", @{term "(cenv_field_type :: c_env \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option)"}),
    ("CEnv.field_address", @{term "(cenv_field_address :: c_env \<Rightarrow> addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option)"}),
    ("CTypeLayoutFragmentSig.sizeof_struct_type", @{term "(fragment_sizeof_struct_type :: c_layout_fragment \<Rightarrow> string \<Rightarrow> int option)"}),
    ("CTypeLayoutFragmentSig.sizeof_union_type", @{term "(fragment_sizeof_union_type :: c_layout_fragment \<Rightarrow> string \<Rightarrow> int option)"}),
    ("CTypeLayoutFragmentSig.sizeof_enum_type", @{term "(fragment_sizeof_enum_type :: c_layout_fragment \<Rightarrow> string \<Rightarrow> int option)"}),
    ("CTypeLayoutFragmentSig.sizeof_alias_type", @{term "(fragment_sizeof_alias_type :: c_layout_fragment \<Rightarrow> string \<Rightarrow> int option)"}),
    ("CTypeLayoutFragmentSig.field_type", @{term "(fragment_field_type :: c_layout_fragment \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option)"}),
    ("CTypeLayoutFragmentSig.field_offset", @{term "(fragment_field_offset :: c_layout_fragment \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> int option)"}),
    ("merge_option", @{term "(merge_option :: 'a option \<Rightarrow> 'a option \<Rightarrow> 'a option)"}),
    ("field_address_lookup", @{term "(field_address_lookup :: (c_object_type \<Rightarrow> string \<Rightarrow> int option) \<Rightarrow>
    addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option)"}),
    ("EmptyCTypeLayoutFragment", @{term "(EmptyCTypeLayoutFragment :: c_layout_fragment)"}),
    ("MergeCTypeLayoutFragment", @{term "(MergeCTypeLayoutFragment :: c_layout_fragment \<Rightarrow> c_layout_fragment \<Rightarrow> c_layout_fragment)"}),
    ("EmptyCEnv", @{term "(EmptyCEnv :: c_env)"}),
    ("sizeof_front_end_type_opt", @{term "(sizeof_front_end_type_with_env_opt :: c_env \<Rightarrow> front_end_type \<Rightarrow> int option)"}),
    ("sizeof_c_object_type_opt", @{term "(sizeof_c_object_type_with_env_opt :: c_env \<Rightarrow> c_object_type \<Rightarrow> int option)"}),
    ("rvalue_expr_type_opt", @{term "(rvalue_expr_type_with_env_opt :: c_env \<Rightarrow> rvalue_expr \<Rightarrow> c_object_type option)"}),
    ("lvalue_expr_type_opt", @{term "(lvalue_expr_type_with_env_opt :: c_env \<Rightarrow> lvalue_expr \<Rightarrow> c_object_type option)"}),
    ("eval_addr_expr_opt", @{term "(eval_addr_expr_with_env_opt :: c_env \<Rightarrow> rvalue_expr \<Rightarrow> addr option)"}),
    ("eval_lvalue_expr_opt", @{term "(eval_lvalue_expr_with_env_opt :: c_env \<Rightarrow> lvalue_expr \<Rightarrow> addr option)"}),
    ("sizeof_front_end_type", @{term "(sizeof_front_end_type_with_env :: c_env \<Rightarrow> front_end_type \<Rightarrow> int)"}),
    ("sizeof_c_object_type", @{term "(sizeof_c_object_type_with_env :: c_env \<Rightarrow> c_object_type \<Rightarrow> int)"}),
    ("rvalue_expr_type", @{term "(rvalue_expr_type_with_env :: c_env \<Rightarrow> rvalue_expr \<Rightarrow> c_object_type)"}),
    ("lvalue_expr_type", @{term "(lvalue_expr_type_with_env :: c_env \<Rightarrow> lvalue_expr \<Rightarrow> c_object_type)"}),
    ("eval_addr_expr", @{term "(eval_addr_expr_with_env :: c_env \<Rightarrow> rvalue_expr \<Rightarrow> addr)"}),
    ("eval_lvalue_expr", @{term "(eval_lvalue_expr_with_env :: c_env \<Rightarrow> lvalue_expr \<Rightarrow> addr)"}),
    ("rvalue_expr_equiv", @{term "(rvalue_expr_equiv_with_env :: c_env \<Rightarrow> rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool)"}),
    ("lvalue_expr_equiv", @{term "(lvalue_expr_equiv_with_env :: c_env \<Rightarrow> lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool)"}),
    ("Struct", @{term "(Struct :: struct_or_union)"}),
    ("Union", @{term "(Union :: struct_or_union)"}),
    ("Composite", @{term "(Composite :: string \<Rightarrow> struct_or_union \<Rightarrow> (string * front_end_type) list \<Rightarrow> composite_definition)"})
];
  val _ = List.app (fn (name,t) => case Term.head_of t of Const _ => ()
    | _ => error ("Public declaration resolved as a free term instead of a checked constant: " ^ name)) typed_public_terms;
\<close>

unbundle no proper_relation_syntax

end
