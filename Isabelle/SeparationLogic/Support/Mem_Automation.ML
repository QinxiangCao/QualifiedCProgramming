(* Source-shaped address case split.  Atomization is only an internal proof
   device: the original premise spine is restored without simplification. *)
structure QCP_Mem_Automation =
struct
  fun move_guard_last ctxt ct =
    let
      val t = Thm.term_of ct;
      val ps = Logic.strip_imp_prems t;
      val c = Logic.strip_imp_concl t;
      val qs = (case ps of [] => [] | p :: rest => rest @ [p]);
      val u = Logic.list_implies (qs,c);
      fun direction from order =
        let
          val base = Thm.assume (Thm.cterm_of ctxt from);
          val proof = fold (fn p => fn th =>
            Thm.implies_elim th (Thm.assume (Thm.cterm_of ctxt p)))
            (Logic.strip_imp_prems from) base;
        in Thm.implies_intr (Thm.cterm_of ctxt from)
          (fold_rev (Thm.implies_intr o Thm.cterm_of ctxt) order proof) end;
    in Thm.equal_intr (direction t qs) (direction u ps) end;

  fun addr_destruct rule ctxt x y = Subgoal.FOCUS_PARAMS
    (fn {context, concl, ...} =>
      let
        val atom = Object_Logic.atomize context concl;
        val original = Thm.term_of (Thm.rhs_of atom);
        val b = @{term addr_eqb} $ x $ y;
        val p = Abs ("b", @{typ bool},
          Term.abstract_over (b, HOLogic.dest_Trueprop original));
        val instantiated = Drule.infer_instantiate context
          [(("P",0),Thm.cterm_of context p),
           (("x",0),Thm.cterm_of context x),
           (("y",0),Thm.cterm_of context y)] rule;
        fun restore value =
          let val branch = Envir.beta_norm
            (Abs ("b", @{typ bool}, Term.abstract_over (b,Thm.term_of concl)) $ value)
          in Conv.implies_conv Conv.all_conv
            (K (Thm.symmetric (Object_Logic.atomize context (Thm.cterm_of context branch)))) end;
      in
        CONVERSION (K atom) 1 THEN
        (fn st => Thm.bicompose (SOME context)
          {flatten=false,match=false,incremented=false}
          (false,instantiated,2) 1 st) THEN
        CONVERSION (restore @{term True}) 1 THEN
        CONVERSION (restore @{term False}) 2 THEN
        ALLGOALS (CONVERSION (move_guard_last context))
      end) ctxt;

  fun contradiction ctxt = SOLVED' (eresolve_tac ctxt [@{thm FalseE},@{thm notE}]
    THEN_ALL_NEW FIRST' [assume_tac ctxt,resolve_tac ctxt [@{thm refl},@{thm TrueI}]]);

  fun discriminate ctxt = Subgoal.FOCUS (fn {context,prems,...} =>
    let
      val facts = prems @ Assumption.all_prems_of context;
      val names = fold (Term.fold_types (fn Type (n,_) => insert (op =) n | _ => I)
        o Thm.prop_of) facts [];
      val sugars = map_filter (Ctr_Sugar.ctr_sugar_of context) names;
      val rules = maps (fn sugar => #injects sugar @ #distincts sugar) sugars;
      val c = put_simpset HOL_basic_ss context addsimps rules;
      val false_fact = get_first (fn th =>
        let val th' = Simplifier.full_simplify c th
        in if Thm.concl_of th' aconv @{prop False} then SOME th' else NONE end) facts;
    in case false_fact of NONE => no_tac
      | SOME th => resolve_tac context [th RS @{thm FalseE}] 1 end) ctxt;

  (* Only the selected fact is decomposed. Other hypotheses and the goal are
     opaque to this structural transformation; blast proves its propositional
     elimination rule, not the user's remaining goals. *)
  fun destruct_selected fact ctxt = Subgoal.FOCUS_PARAMS
    (fn {context,concl,...} =>
      let
        val selected = Thm.concl_of fact;
        val original = Thm.term_of concl;
        val premises = Logic.strip_imp_prems original;
        val goal = Logic.strip_imp_concl original;
        fun locate _ [] = NONE
          | locate front (p::ps) = if p aconv selected then SOME (rev front,ps)
              else locate (p::front) ps;
        val (front,back,inserted) = (case locate [] premises of
          SOME (a,b) => (a,b,false) | NONE => (premises,[],true));
        fun expand [] leaves vars _ = [(vars,rev leaves)]
          | expand (t::ts) leaves vars c =
            (case t of
              Const (n,_) $ a $ b =>
                if n = @{const_name HOL.conj} then expand (a::b::ts) leaves vars c
                else if n = @{const_name HOL.disj} then
                  expand (a::ts) leaves vars c @ expand (b::ts) leaves vars c
                else expand ts (HOLogic.mk_Trueprop t::leaves) vars c
            | Const (n,_) $ (body as Abs (name,T,_)) =>
                if n = @{const_name HOL.Ex} then
                  let val ([fresh],c') = Variable.variant_fixes [name] c;
                      val v = Free (fresh,T)
                  in expand (Envir.beta_norm (body $ v)::ts) leaves (vars@[v]) c' end
                else expand ts (HOLogic.mk_Trueprop t::leaves) vars c
            | _ => expand ts (HOLogic.mk_Trueprop t::leaves) vars c);
        val branches = expand [HOLogic.dest_Trueprop selected] [] [] context;
        val residuals = map (fn (vars,leaves) => fold_rev Logic.all vars
          (Logic.list_implies (front @ leaves @ back,goal))) branches;
        val source = if inserted then Logic.list_implies (premises@[selected],goal) else original;
        val inference = Goal.prove context [] [] (Logic.list_implies (residuals,source))
          (fn {context,...} => blast_tac context 1);
        val inference = if inserted then
          let
            val cprems = map (Thm.cterm_of context) premises;
            val branches = map (Thm.cterm_of context) residuals;
            val proof = fold (fn p => fn th => Thm.implies_elim th (Thm.assume p))
              (branches@cprems) inference;
            val proof = Thm.implies_elim proof fact;
          in fold_rev Thm.implies_intr (branches@cprems) proof end
          else inference;
      in (fn st => Thm.bicompose (SOME context)
        {flatten=false,match=false,incremented=false}
        (false,inference,length residuals) 1 st) THEN
        ALLGOALS (TRY o (discriminate context ORELSE' contradiction context)) end) ctxt;

  fun substitute_equalities ctxt = Subgoal.FOCUS_PARAMS (fn {context,concl,...} =>
    let
      val original = Thm.term_of concl;
      val premises = Logic.strip_imp_prems original;
      val conclusion = Logic.strip_imp_concl original;
      fun variable (Free _) = true | variable (Var _) = true | variable _ = false;
      fun choose (i,p) =
        let val (a,b) = HOLogic.dest_eq (HOLogic.dest_Trueprop p);
            val (v,rhs) = if variable a andalso not (Term.exists_subterm (fn t => t aconv a) b)
              then (a,b) else if variable b andalso not (Term.exists_subterm (fn t => t aconv b) a)
              then (b,a) else raise Match;
            val remaining = map_filter (fn (j,q) => if i=j then NONE else SOME q) (map_index I premises);
            val residual = Term.subst_free [(v,rhs)] (Logic.list_implies (remaining,conclusion));
        in SOME (Goal.prove context [] [] (Logic.mk_implies (residual,original))
          (fn {context,...} => blast_tac context 1)) end
        handle TERM _ => NONE | Match => NONE;
    in case get_first choose (rev (map_index I premises)) of NONE => no_tac
      | SOME rule => (fn st => Thm.bicompose (SOME context)
        {flatten=false,match=false,incremented=false} (false,rule,1) 1 st) end) ctxt;

  fun empty_hypothesis rules ctxt = Subgoal.FOCUS_PARAMS
    (fn {context,concl,...} =>
      let
        val original = Thm.term_of concl;
        val premises = Logic.strip_imp_prems original;
        val conclusion = Logic.strip_imp_concl original;
        fun candidate (rule_index,rule) (index,p) =
          let
            val (_,env) = Pattern.match (Proof_Context.theory_of context)
              (hd (Thm.prems_of rule),p) (Vartab.empty,Vartab.empty);
            val r = Drule.infer_instantiate context
              (map (fn (xi,(_,t)) => (xi,Thm.cterm_of context t)) (Vartab.dest env)) rule;
            val (a,b) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of r));
            fun variable (Free _) = true | variable (Var _) = true | variable _ = false;
            val substitution = if variable a andalso not (Term.exists_subterm (fn t => t aconv a) b)
              then SOME (a,b) else if variable b andalso not (Term.exists_subterm (fn t => t aconv b) a)
              then SOME (b,a) else if rule_index=0 then raise Match else NONE;
            val remaining = map_filter (fn (j,q) => if j=index then NONE else SOME q)
              (map_index I premises);
            val residual = (case substitution of SOME pair =>
                Term.subst_free [pair] (Logic.list_implies (remaining,conclusion))
              | NONE => Logic.list_implies (map_index
                  (fn (j,q) => if j=index then Thm.concl_of r else q) premises,conclusion));
            val proof = Goal.prove context [] [] (Logic.mk_implies (residual,original))
              (fn {context,...} => Method.insert_tac context [r] 1 THEN blast_tac context 1);
          in SOME (rule_index,proof) end
          handle Pattern.MATCH => NONE | Match => NONE;
        val proof = get_first (fn rule => get_first (candidate rule)
          (rev (map_index I premises))) (map_index I rules);
      in case proof of NONE => no_tac | SOME (rule_index,rule) =>
        (fn st => Thm.bicompose (SOME context)
          {flatten=false,match=false,incremented=false} (false,rule,1) 1 st) THEN
        (if rule_index=0 then all_tac else REPEAT_DETERM (substitute_equalities context 1))
      end) ctxt;

  fun solve_empty hypothesis_rules goal_rules ctxt =
    TRY o REPEAT_ALL_NEW (empty_hypothesis hypothesis_rules ctxt ORELSE'
      resolve_tac ctxt goal_rules);
end
