theory CNotation_Behavior_Test imports "SimpleC_SL.CNotation" begin
context CEnv begin
lemma array_shape:
  assumes size: "sizeof_front_end_type (FET_alias name) = n"
  shows "eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const (p+i*n) (FET_alias name)) field)) =
   eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_add_pi (RE_const p (FET_alias name)) i) field))"
  apply const_array_simpl
  apply (rule size)
  apply (rule refl)
  done
lemma eval_shape:
  assumes type: "rvalue_expr_type R = (COT_base t)" and addr: "eval_addr_expr R = x"
  shows "eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const x t) field)) = eval_addr_expr (RE_addr_of (LE_arrow_field R field))"
  using type addr
  by (simp add: eval_addr_expr_addr_of eval_lvalue_expr_arrow_field eval_addr_expr_const rvalue_expr_type_with_env_def)
ML \<open>
  val ctxt = @{context};
  fun check_method name source expected =
    let val prop = Syntax.read_prop ctxt source;
        val (method,_) = Method.read_closure_input ctxt (Input.string name);
        val result = Method.evaluate_runtime method ctxt [] (ctxt,Goal.init (Thm.cterm_of ctxt prop))
          |> Seq.filter_results |> Seq.pull
    in case (result,expected) of
      (NONE,NONE) => ()
    | (SOME ((_,st),_),SOME text) =>
        if length (Thm.prems_of st)=1 andalso
          hd (Thm.prems_of st) aconv Syntax.read_prop ctxt text then ()
        else error (name ^ " residual mismatch: " ^ Thm.string_of_thm ctxt st)
    | _ => error (name ^ " failure boundary changed") end;
  val _ = check_method "const_array_simpl" "True" NONE;
  val _ = check_method "const_array_simpl"
    "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p+i*4) FET_int) field)) = z" NONE;
  val _ = check_method "csimpl" "True" (SOME "True");
  val _ = check_method "csimpl"
    "eval_addr_expr (RE_addr_of (LE_dot_field l f)) = z"
    (SOME "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of l) f)) = z");
  val _ = check_method "csimpl"
    "eval_addr_expr (RE_const x t) = z \<Longrightarrow> P"
    (SOME "eval_addr_expr (RE_const x t) = z \<Longrightarrow> P");
\<close>
end
ML \<open>
  val s = @{term "s::string"};
  val l = @{term "l::lvalue_expr"};
  val _ = if CNotation_Syntax.get_lvalue_expr s aconv (@{term LE_var} $ s)
    andalso CNotation_Syntax.get_lvalue_expr l aconv l then ()
    else error "get_lvalue_expr branch mismatch";
  val _ = (case Exn.capture CNotation_Syntax.get_lvalue_expr @{term "n::int"} of
    Exn.Exn (TERM _) => () | _ => error "get_lvalue_expr accepted wrong type");
\<close>
end
