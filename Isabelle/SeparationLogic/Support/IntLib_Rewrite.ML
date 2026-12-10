(* Conditional rewriting with source-shaped residual goals: rewritten goal
   first, each source premise once afterwards. No broad simplifier is used. *)
structure QCP_IntLib_Rewrite =
struct
  fun solve ctxt i = SOLVED' (fn j =>
    Method.insert_tac ctxt (Assumption.all_prems_of ctxt) j THEN
    FIRST' [assume_tac ctxt, Lin_Arith.tac ctxt] j) i;

  fun instantiate ctxt rule x n =
    Drule.infer_instantiate ctxt
      [(("x", 0), Thm.cterm_of ctxt x), (("n", 0), Thm.cterm_of ctxt n)] rule;

  fun rewrite ctxt rule = Subgoal.FOCUS (fn {context, concl, ...} =>
    let
      val guards = Thm.cprems_of rule;
      val equation = fold (fn guard => fn th =>
        Thm.implies_elim th (Thm.assume guard)) guards rule;
      val meta_equation = equation RS @{thm eq_reflection};
      val conv = Conv.top_sweep_conv (K (Conv.rewr_conv meta_equation)) context;
      val changed = conv concl;
      val result = Thm.rhs_of changed;
    in
      if Thm.term_of concl aconv Thm.term_of result then no_tac
      else
        let
          val proof = Thm.equal_elim (Thm.symmetric changed) (Thm.assume result);
          val inference = fold_rev Thm.implies_intr (result :: guards) proof;
        in resolve_tac context [inference] 1 THEN ALLGOALS (TRY o solve context) end
    end) ctxt;

  fun last_step unsigned_rule signed_rule ctxt t =
    (case t of
      Const (name, _) $ x $ n =>
        if name = @{const_name unsigned_last_nbits} then
          rewrite ctxt (instantiate ctxt unsigned_rule x n)
        else if name = @{const_name signed_last_nbits} then
          rewrite ctxt (instantiate ctxt signed_rule x n)
        else K no_tac
    | _ => K no_tac);

  fun occurrences wanted t =
    let
      val here = (case t of Const (name, _) $ _ $ _ =>
        if name = wanted andalso not (Term.is_open t) then [t] else [] | _ => []);
      val below = (case t of f $ x => occurrences wanted f @ occurrences wanted x
        | Abs (_, _, body) => occurrences wanted body | _ => []);
    in here @ below end;

  fun first_lastbits t =
    get_first SOME (occurrences @{const_name unsigned_last_nbits} t @
      occurrences @{const_name signed_last_nbits} t);

  fun last_repeat unsigned_rule signed_rule ctxt =
    let
      fun step i = Subgoal.FOCUS (fn {context, concl, ...} =>
        (case first_lastbits (Thm.term_of concl) of
          NONE => no_tac
        | SOME t => last_step unsigned_rule signed_rule context t 1)) ctxt i;
    in TRY o REPEAT_ALL_NEW (CHANGED o step) end;

  fun first_matching ctxt pattern t =
    let
      fun at node =
        if Term.is_open node then NONE
        else SOME (Pattern.match (Proof_Context.theory_of ctxt)
          (pattern, node) (Vartab.empty, Vartab.empty))
          handle Pattern.MATCH => NONE;
      fun search node =
        (case at node of SOME env => SOME env | NONE =>
          (case node of f $ x =>
            (case search f of SOME env => SOME env | NONE => search x)
          | Abs (_, _, b) => search b | _ => NONE));
    in search t end;

  fun rule_instance ctxt rule goal =
    let val (lhs, _) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of rule)) in
      (case first_matching ctxt lhs goal of
        NONE => NONE
      | SOME (_, env) => SOME (Drule.infer_instantiate ctxt
          (map (fn (xi, (_, t)) => (xi, Thm.cterm_of ctxt t)) (Vartab.dest env)) rule))
    end;

  fun rules_step rules fallback ctxt = Subgoal.FOCUS (fn {context, concl, ...} =>
    let
      val goal = Thm.term_of concl;
      fun choose [] =
            (case fallback of NONE => no_tac | SOME c =>
              SOLVED' (resolve_tac context [c] THEN_ALL_NEW solve context) 1)
        | choose (r :: rs) =
            (case rule_instance context r goal of
              NONE => choose rs
            | SOME instantiated => rewrite context instantiated 1);
    in choose rules end) ctxt;

  fun rules_repeat rules fallback ctxt = TRY o REPEAT_ALL_NEW (CHANGED o rules_step rules fallback ctxt);

  fun simplify groups ctxt =
    let
      val (uu, ss, us, su) = groups;
      val u = @{const_name unsigned_last_nbits};
      val s = @{const_name signed_last_nbits};
      fun nested name width t = exists (fn _ $ _ $ n => n aconv width | _ => false)
        (occurrences name t);
      fun select first second (_ $ x $ n) =
            if nested u n x then SOME first
            else if nested s n x then SOME second else NONE
        | select _ _ _ = NONE;
      fun step i = Subgoal.FOCUS (fn {context, concl, ...} =>
        let
          val goal = Thm.term_of concl;
          val chosen = (case get_first (select uu us) (occurrences u goal) of
              SOME group => SOME group
            | NONE => get_first (select su ss) (occurrences s goal));
        in case chosen of NONE => no_tac
          | SOME (rules, fallback) => rules_repeat rules fallback context 1
        end) ctxt i;
    in TRY o REPEAT_ALL_NEW (CHANGED o step) end;
end;
