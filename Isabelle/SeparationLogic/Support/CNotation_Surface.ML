(* Surface syntax only. All results are applications of existing locale operations. *)
structure CNotation_Surface =
struct
  (* Resolve only input markers after ordinary type inference. There is no
     output overloading and no logical operation left for proofs to unfold. *)
  fun is_address_marker (Const (c,_)) = c = @{const_name surface_lvalue}
    | is_address_marker _ = false;
  fun has_address_marker t = Term.exists_subterm is_address_marker t;
  fun resolve_address_atom (t as Const (c,T)) =
        if c <> @{const_name surface_lvalue} then t
        else if T = @{typ "string \<Rightarrow> lvalue_expr"} then @{term LE_var}
        else if T = @{typ "lvalue_expr \<Rightarrow> lvalue_expr"}
          then Abs ("x", @{typ lvalue_expr}, Bound 0)
        else t
    | resolve_address_atom t = t;
  fun check_address_operands _ = map (fn t => if has_address_marker t
    then Envir.beta_norm (Term.map_aterms resolve_address_atom t) else t);
  fun reject_address_marker _ = map (fn t => if has_address_marker t
    then error "Address notation requires a string variable name or an lvalue expression" else t);

  (* Parenthesized native HOL terms already have the lvalue-entry embedding
     path. Reject its duplicate via the rvalue-entry grouping path. *)
  val ast_translations =
    [("_qcp_c_lgroup", fn _ => fn [Ast.Appl (Ast.Constant "_qcp_c_rembed" :: ts)] =>
        raise Ast.AST ("Use the native parenthesized path",ts)
      | [t] => t | ts => raise Ast.AST ("SimpleC grouping arity",ts))];

  fun sizeof ctxt ty =
    let val operation = Syntax.read_term ctxt "sizeof_front_end_type"
    in
      if fastype_of operation = @{typ "front_end_type \<Rightarrow> int"}
      then operation $ ty
      else error "SimpleC sizeof notation requires an active c_layout_operations_Internal instance"
    end;

  fun fixed ty ctxt [] = sizeof ctxt ty
    | fixed _ _ ts = raise TERM ("SimpleC fixed sizeof arity", ts);
  fun named constructor ctxt [name] = sizeof ctxt (constructor $ name)
    | named _ _ ts = raise TERM ("SimpleC named sizeof arity", ts);

  val primitive_types =
      [("int", @{term FET_int}), ("bool", @{term FET_bool}),
       ("char", @{term FET_char}), ("int64", @{term FET_int64}),
       ("short", @{term FET_short}), ("uint", @{term FET_uint}),
       ("uchar", @{term FET_uchar}), ("uint64", @{term FET_uint64}),
       ("int128", @{term FET_int128}), ("uint128", @{term FET_uint128}),
       ("ushort", @{term FET_ushort}), ("float", @{term FET_float}),
       ("double", @{term FET_double}), ("longdouble", @{term FET_long_double}),
       ("ptr", @{term FET_ptr})];

  fun identity _ [x] = x | identity _ ts = raise TERM ("SimpleC grouping arity",ts);
  fun binary constructor _ [x,y] = constructor $ x $ y
    | binary _ _ ts = raise TERM ("SimpleC binary syntax arity",ts);
  fun address evaluated ctxt [x] =
        let val lvalue = Syntax.const @{const_name surface_lvalue} $ x;
            val expression = @{term RE_addr_of} $ lvalue
        in if not evaluated then expression else
          let val operation = Syntax.read_term ctxt "eval_addr_expr"
          in if fastype_of operation = @{typ "rvalue_expr \<Rightarrow> int"}
             then operation $ expression
             else error "SimpleC address notation requires an eval_addr_expr instance"
          end
        end
    | address _ _ ts = raise TERM ("SimpleC address syntax arity",ts);
  fun tag ty _ [x] = @{term RE_const} $ x $ ty
    | tag _ _ ts = raise TERM ("SimpleC type-tag arity",ts);
  fun named_tag constructor _ [x,name] = @{term RE_const} $ x $ (constructor $ name)
    | named_tag _ _ ts = raise TERM ("SimpleC named type-tag arity",ts);

  val expression_translations =
    [("_qcp_c_lembed",identity),("_qcp_c_rembed",identity),("_qcp_c_lgroup",identity),
     ("_qcp_c_eval",address true),
     ("_qcp_c_laddr",address false),("_qcp_c_raddr",address false),
     ("_qcp_c_arrow",binary @{term LE_arrow_field}),
     ("_qcp_c_index",binary @{term LE_array_subst}),
     ("_qcp_c_dot",binary @{term LE_dot_field}),
     ("_qcp_c_plus",binary @{term RE_add_pi}),
     ("_qcp_c_minus",binary @{term RE_sub_pi})] @
    maps (fn (name,ty) => [("_qcp_c_ltag_" ^ name,tag ty),
                           ("_qcp_c_rtag_" ^ name,tag ty)]) primitive_types @
    [("_qcp_c_ltag_struct",named_tag @{term FET_struct}),
     ("_qcp_c_rtag_struct",named_tag @{term FET_struct}),
     ("_qcp_c_ltag_alias",named_tag @{term FET_alias}),
     ("_qcp_c_rtag_alias",named_tag @{term FET_alias})];

  val translations =
    map (fn (name,ty) => ("_qcp_sizeof_" ^ name, fixed ty)) primitive_types @
    [("_qcp_sizeof_struct", named @{term FET_struct}),
     ("_qcp_sizeof_union", named @{term FET_union}),
     ("_qcp_sizeof_alias", named @{term FET_alias})] @ expression_translations;
end;
