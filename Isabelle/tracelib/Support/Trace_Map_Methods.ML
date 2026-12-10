structure Trace_Map_Methods =
struct

fun dictionaries left right t =
  let
    val here = (case strip_comb t of
        (Const (c,_),D::x::y::_) =>
          if c = @{const_name eq_dec} andalso x aconv left andalso y aconv right then [D]
          else if c = @{const_name EqDec_Operations.t_set} andalso
            (y aconv left orelse y aconv right) then [D] else []
      | _ => []);
  in here @ (case t of f $ x => dictionaries left right f @ dictionaries left right x
      | Abs (_,_,body) => dictionaries left right body | _ => []) end;

fun decision left right context facts D =
  let
    val T = fastype_of left;
    val decision = Const (@{const_name eq_dec},fastype_of D --> T --> T --> HOLogic.boolT) $ D $ left $ right;
    val proposition = HOLogic.mk_Trueprop (HOLogic.mk_eq (decision,HOLogic.mk_eq (left,right)));
  in Goal.prove context [] [] proposition (fn {context=ctxt,...} =>
      Method.insert_tac ctxt facts 1 THEN
      (resolve_tac ctxt (facts @ @{thms EqDec.eq_dec_correct}) 1 THEN ALLGOALS (assume_tac ctxt)))
  end;

fun simplify reflexive left right context = Method.SIMPLE_METHOD'
  (Subgoal.FOCUS (fn {context=ctxt,concl,prems,...} =>
    let
      val facts = prems @ Monad_Source_Context.proof_facts ctxt;
      val candidates = distinct (op aconv)
        (maps (dictionaries left right) (Thm.term_of concl :: map Thm.prop_of facts));
      fun selected D =
        let val correct = decision left right ctxt facts D;
            val rules = @{thms EqDec_Operations.t_set_def if_True if_False simp_thms} @ [correct];
            val rewrite = asm_full_simp_tac (put_simpset HOL_basic_ss ctxt addsimps rules);
        in if reflexive then rewrite 1 THEN TRY (resolve_tac ctxt @{thms refl} 1)
           else Monad_Methods.case_scrutinee_tac ctxt
             (the (Ctr_Sugar.ctr_sugar_of ctxt @{type_name bool})) (HOLogic.mk_eq (left,right))
             THEN ALLGOALS rewrite THEN ALLGOALS (TRY o Monad_Methods.source_auto_tac ctxt) end
        handle ERROR _ => no_tac | THM _ => no_tac;
    in FIRST (map selected candidates) end
    handle TERM _ => no_tac | Option.Option => no_tac) context);

end;
