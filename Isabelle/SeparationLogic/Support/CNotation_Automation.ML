(* Relation-preserving rewriting. A source rvalue/lvalue equivalence is lifted
   only through registered source constructors and observations. It is never
   promoted to HOL expression equality. *)
structure QCP_CNotation_Automation =
struct
  type laws = {arrow:thm, array:thm, dot:thm, add:thm, sub:thm, addr:thm,
    eval:thm, rleft:thm, rright:thm, lleft:thm, lright:thm};

  fun refl ctxt t = Drule.infer_instantiate ctxt
    [(("x",0),Thm.cterm_of ctxt t)] @{thm refl};

  fun relation th = let val (f,args) = strip_comb (HOLogic.dest_Trueprop (Thm.concl_of th))
    in case args of [a,b] => (f,a,b) | _ => raise THM ("Not a binary relation",0,[th]) end;

  fun instance ctxt pattern rule t =
    let
      val (_,env) = Pattern.match (Proof_Context.theory_of ctxt)
        (pattern,t) (Vartab.empty,Vartab.empty);
      val vars = Term.add_vars (Thm.prop_of rule) [];
      val inst = Vartab.dest env |> map_filter (fn (xi,(T,u)) =>
        if member (op =) vars (xi,T) then SOME (xi,Thm.cterm_of ctxt u) else NONE);
    in SOME (Drule.infer_instantiate ctxt inst rule) end
    handle Pattern.MATCH => NONE;

  fun expression (laws:laws) ctxt rule =
    let
      val (_,pattern,_) = relation rule;
      fun rv t = (case instance ctxt pattern rule t of SOME th => SOME th | NONE =>
        (case t of
          Const (n,_) $ a $ i =>
            if n = @{const_name RE_add_pi} then Option.map (fn th => #add laws OF [th,refl ctxt i]) (rv a)
            else if n = @{const_name RE_sub_pi} then Option.map (fn th => #sub laws OF [th,refl ctxt i]) (rv a)
            else NONE
        | Const (n,_) $ a => if n = @{const_name RE_addr_of}
            then Option.map (fn th => #addr laws OF [th]) (lv a) else NONE
        | _ => NONE))
      and lv t = (case t of Const (n,_) $ a $ i =>
          if n = @{const_name LE_arrow_field} then
            Option.map (fn th => #arrow laws OF [th,refl ctxt i]) (rv a)
          else if n = @{const_name LE_array_subst} then
            Option.map (fn th => #array laws OF [th,refl ctxt i]) (lv a)
          else if n = @{const_name LE_dot_field} then
            Option.map (fn th => #dot laws OF [th,refl ctxt i]) (lv a)
          else NONE
        | _ => NONE);
    in (rv,lv) end;

  fun observation (laws:laws) ctxt rule ct =
    let
      val (rv,lv) = expression laws ctxt rule;
      val (r,_,_) = relation rule;
      val (l,_,_) = relation (#arrow laws);
      val (eval_lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of (#eval laws)));
      val eval = fst (Term.dest_comb eval_lhs);
      val proof = (case Thm.term_of ct of
        f $ a $ b => if f aconv r then
          (case rv a of SOME th => SOME (#rleft laws OF [th])
           | NONE => Option.map (fn th => #rright laws OF [th]) (rv b))
          else if f aconv l then
          (case lv a of SOME th => SOME (#lleft laws OF [th])
           | NONE => Option.map (fn th => #lright laws OF [th]) (lv b)) else NONE
      | f $ a => if f aconv eval then Option.map (fn th => #eval laws OF [th]) (rv a) else NONE
      | _ => NONE);
    in case proof of NONE => raise CTERM ("No registered source observation",[ct])
      | SOME th => Conv.rewr_conv (th RS @{thm eq_reflection}) ct end;

  fun rewrite_once laws ctxt rule i st =
    let val used = Unsynchronized.ref false;
        fun conversion ct = if !used then raise CTERM ("Already rewritten",[ct])
          else let val th = observation laws ctxt rule ct
               in used := true; th end
    in CHANGED (CONVERSION (Conv.top_sweep_conv (K conversion) ctxt) i) st end;

  fun first_instance ctxt pattern rule t =
    if Term.is_open t then NONE else
    (case instance ctxt pattern rule t of SOME th => SOME th | NONE =>
      (case t of f $ x => (case first_instance ctxt pattern rule f of
          SOME th => SOME th | NONE => first_instance ctxt pattern rule x)
        | Abs (_,_,body) => first_instance ctxt pattern rule body | _ => NONE));

  fun const_array laws first second ctxt = Subgoal.FOCUS (fn {context,concl,...} =>
    let
      val (eval_lhs,_) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of (#eval laws)));
      val eval = fst (Term.dest_comb eval_lhs);
      fun choose rule =
        let val (_,lhs,_) = relation rule;
            val field = Var (("qcp_field",9),@{typ string});
            val pattern = eval $ (@{term RE_addr_of} $ (@{term LE_arrow_field} $ lhs $ field))
        in first_instance context pattern rule (Thm.term_of concl) end;
      val selected = (case choose first of SOME r => SOME r | NONE => choose second);
    in case selected of NONE => no_tac | SOME r =>
      CHANGED (TRY (REPEAT_DETERM (rewrite_once laws context r 1))) end) ctxt;

end
