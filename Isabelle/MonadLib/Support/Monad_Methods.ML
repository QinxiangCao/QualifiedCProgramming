(* Source-directed rewriting, without ambient simp rules or unrelated hypotheses. *)
structure Monad_Methods =
struct

fun meta_rules ctxt rules =
  let val basic = map (Local_Defs.meta_rewrite_rule ctxt) rules
  in basic @ map (perhaps (try Drule.abs_def)) basic end;

fun rewrite_named rules name (ctxt, goal) =
  let
    val actual = Monad_Source_Context.actual_name ctxt name;
    val old = Proof_Context.get_thms ctxt actual;
    val rewritten = map (Local_Defs.unfold ctxt rules) old;
    val ctxt' = Proof_Context.put_thms false (actual, SOME rewritten) ctxt;
  in Seq.single (Seq.Result (ctxt', goal)) end;

fun named_method get_rules name _ =
  Method.CONTEXT_METHOD (fn _ => fn (ctxt, goal) =>
    rewrite_named (get_rules ctxt) name (ctxt, goal));

fun goal_method get_rules ctxt =
  Method.SIMPLE_METHOD' (fn i => fn goal =>
    if i < 1 orelse Thm.nprems_of goal < i then Seq.empty else let
      val conv = Conv.params_conv ~1
        (fn context => Conv.concl_conv ~1
          (Raw_Simplifier.rewrite context false (meta_rules context (get_rules context)))) ctxt;
    in Seq.single (Conv.gconv_rule conv i goal) end);

fun rewrite_method get_rules name_opt ctxt =
  (case name_opt of
      NONE => goal_method get_rules ctxt
    | SOME name => named_method get_rules name ctxt);

val source_unfold = rewrite_method
  (fn context => Named_Theorems.get context @{named_theorems monad_unfold});

fun instantiate_rule rule bindings ctxt =
  let
    val instances = map (fn (name, value) => ((name, 0), Thm.cterm_of ctxt value)) bindings;
    val instantiated = Drule.infer_instantiate ctxt instances rule;
  in Method.SIMPLE_METHOD' (resolve_tac ctxt [instantiated]) end;

(* A source rewrite with explicit holes first fixes one instance, then rewrites
   its original occurrences. Do not revisit a recursive right-hand side. *)
fun first_instance_conv rule ctxt =
  let
    val selected = Unsynchronized.ref (NONE : thm option);
    fun rewrite context ct =
      (case !selected of
        NONE =>
          if exists (fn (name, _) => Variable.is_fixed context name andalso
                not (Variable.is_fixed ctxt name)) (Term.add_frees (Thm.term_of ct) [])
          then Conv.no_conv ct
          else let val eq = Conv.rewr_conv (Local_Defs.meta_rewrite_rule context rule) ct
          in selected := SOME eq; eq end
      | SOME eq =>
          if Thm.term_of ct aconv Thm.term_of (Thm.lhs_of eq)
          then Conv.rewr_conv eq ct else Conv.no_conv ct);
  in Conv.top_sweep_conv rewrite ctxt end;

fun ordered_instance_conv rules ctxt =
  fold (fn rule => fn conv => Conv.then_conv (conv, first_instance_conv rule ctxt))
    rules Conv.all_conv;

fun loop_method rules NONE ctxt = Method.SIMPLE_METHOD'
      (fn i => CONVERSION (Conv.params_conv ~1
        (fn context => Conv.concl_conv ~1 (ordered_instance_conv rules context)) ctxt) i)
  | loop_method rules (SOME name) _ = Method.CONTEXT_METHOD (fn _ => fn (ctxt, goal) =>
      let
        val actual = Monad_Source_Context.actual_name ctxt name;
        val original = Proof_Context.get_thms ctxt actual;
        val rewritten = map (fn th => Conv.fconv_rule (ordered_instance_conv rules ctxt) th) original;
        val updated = Proof_Context.put_thms false (actual, SOME rewritten) ctxt;
      in Seq.single (Seq.Result (updated, goal)) end);


fun case_scrutinee_tac context sugar scrutinee =
  let
    fun selected_equation th =
      let val (lhs, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.concl_of th))
      in lhs aconv scrutinee orelse rhs aconv scrutinee end
      handle TERM _ => false;
    val reduce = Subgoal.FOCUS_PREMS (fn {context = branch_ctxt, prems, ...} =>
      let val equations = filter selected_equation prems;
          val rules = meta_rules branch_ctxt (equations @ #case_thms sugar)
      in CONVERSION (Conv.concl_conv ~1
        (Raw_Simplifier.rewrite branch_ctxt false rules)) 1 end) context;
  in Induct.cases_tac context false [[SOME scrutinee]] NONE [] 1
    THEN ALLGOALS reduce end;

(* Destruct only the scrutinee at the program head, in datatype constructor
   order. This is the source Hoare match branch, not arbitrary goal splitting. *)
fun program_cases_method hoare_name ctxt = Method.SIMPLE_METHOD'
  (Subgoal.FOCUS (fn {context, concl, ...} =>
    let
      val (head, args) = strip_comb (HOLogic.dest_Trueprop (Thm.term_of concl));
      val _ = if fst (dest_Const head) = hoare_name andalso length args = 3
        then () else raise Match;
      val (case_head, case_args) = strip_comb (nth args 1);
      val sugar = the (Ctr_Sugar.ctr_sugar_of_case context (fst (dest_Const case_head)));
      val scrutinee = nth case_args (length (#ctrs sugar));
    in case_scrutinee_tac context sugar scrutinee end
    handle Match => no_tac | Option.Option => no_tac | TERM _ => no_tac
      | Subscript => no_tac) ctxt);


fun solved tactic = tactic THEN (fn st => if Thm.nprems_of st = 0 then Seq.single st else Seq.empty);
fun source_auto_tac ctxt = SELECT_GOAL (fn st =>
  let val clean = Proof_Context.init_global (Proof_Context.theory_of ctxt)
        |> Variable.declare_term (Thm.prop_of st);
      val facts = Monad_Source_Context.proof_facts ctxt
  in TRY (solved (Method.insert_tac clean facts 1 THEN auto_tac clean)) st end);
fun source_tauto_tac ctxt i st =
  if i > Thm.nprems_of st then Seq.single st else
    SELECT_GOAL (TRY (solved (NO_CONTEXT_TACTIC ctxt
      (Method.method_cmd ctxt (Token.make_src (@{method iprover}, Position.none) []) ctxt [])))) i st;

fun consequence_method pre post first ctxt = Method.SIMPLE_METHOD'
  (SELECT_GOAL (let val i = 1 in
    (case (pre, post) of
       (SOME pre_rule, SOME post_rule) => resolve_tac ctxt [pre_rule] i THEN
         resolve_tac ctxt [post_rule] (i+1) THEN resolve_tac ctxt [first] (i+2)
     | (SOME pre_rule, NONE) => resolve_tac ctxt [pre_rule] i THEN resolve_tac ctxt [first] (i+1)
     | (NONE, SOME post_rule) => resolve_tac ctxt [post_rule] i THEN resolve_tac ctxt [first] (i+1)
     | _ => no_tac) THEN
    ALLGOALS (asm_full_simp_tac ctxt THEN' source_tauto_tac ctxt) end));


(* Dispatch follows the source lambda shape. In particular, a function-valued
   result does not by itself select the explicit pointwise-lambda branch. *)
fun mono_cont_method head_name operations groups ctxt =
  let
    fun solve context i = Subgoal.FOCUS (fn {context = local_ctxt, concl, ...} =>
      let
        val (head, args) = strip_comb (HOLogic.dest_Trueprop (Thm.term_of concl));
        val _ = if fst (dest_Const head) = head_name andalso length args = 6
          then () else raise Match;
        val func = List.last args;
        fun rules category = Named_Theorems.get local_ctxt (the (AList.lookup (op =) groups category));
        fun apply_rules category = FIRST (map (fn th =>
          (resolve_tac local_ctxt [th] THEN_ALL_NEW (solve local_ctxt)) 1) (rules category));
        fun application name T body =
          (case body of f $ arg =>
             if Term.loose_bvar1 (arg, 0) then no_tac else
               FIRST (map (fn th =>
                 let val specialized = Drule.infer_instantiate local_ctxt
                       [( ("f", 0), Thm.cterm_of local_ctxt (Abs (name, T, f))),
                        ( ("i", 0), Thm.cterm_of local_ctxt arg)] th
                 in (resolve_tac local_ctxt [specialized] THEN_ALL_NEW (solve local_ctxt)) 1 end)
                 (rules "at"))
           | _ => no_tac);
        fun branch (Abs (name, T, body)) =
              if body aconv Bound 0 then apply_rules "id"
              else (case body of Abs _ => apply_rules "pointwise" | _ =>
                let val (body_head, _) = strip_comb body;
                    val name_head = (case body_head of Const (n, _) => n | _ => "")
                    fun is_op category = member (op =) (the (AList.lookup (op =) operations category)) name_head
                in if is_op "bind" then apply_rules "bind"
                   else if is_op "choice" then apply_rules "choice"
                   else if (case body_head of Const (n, _) => is_some (Ctr_Sugar.ctr_sugar_of_case local_ctxt n) | _ => false) then
                     let val sugar = the (Ctr_Sugar.ctr_sugar_of_case local_ctxt (fst (dest_Const body_head)));
                         val scrutinee = nth (snd (strip_comb body)) (length (#ctrs sugar))
                     in if Term.loose_bvar1 (scrutinee, 0) then no_tac else
                       case_scrutinee_tac local_ctxt sugar scrutinee THEN ALLGOALS (solve local_ctxt) end
                   else if is_op "rec" then apply_rules "rec"
                   else if is_op "fix" then apply_rules "fix"
                   else if not (Term.loose_bvar1 (body, 0)) then apply_rules "const"
                   else application name T body end)
          | branch func =
              (case strip_comb func of (Const (n, _), _) =>
                 if member (op =) (the (AList.lookup (op =) operations "bind")) n then apply_rules "bind" else no_tac
               | _ => no_tac);
      in assume_tac local_ctxt 1 ORELSE
        resolve_tac local_ctxt (filter (fn th => Thm.nprems_of th = 0 andalso
          null (Term.strip_all_vars (Thm.prop_of th))) (Assumption.all_prems_of local_ctxt)) 1
        ORELSE branch func end
      handle Match => no_tac | Option.Option => no_tac | TERM _ => no_tac) context i;
  in Method.SIMPLE_METHOD' (SOLVED' (solve ctxt)) end;


fun rec_conversion rec_names left_rules right_rules solver ctxt ct =
  let
    val original = Thm.term_of ct;
    val (relation_lhs, rhs) = Term.dest_comb original;
    val (relation, lhs) = Term.dest_comb relation_lhs;
    fun is_rec t = (case strip_comb t of (Const (name, _), args) =>
      member (op =) rec_names (name, length args) | _ => false);
    val left = is_rec lhs;
    val rec_term = if left then lhs else if is_rec rhs then rhs else raise Match;
    val func = List.last (snd (strip_comb rec_term));
    val expanded = Envir.beta_norm (func $ rec_term);
    val result = if left then relation $ expanded $ rhs else relation $ lhs $ expanded;
    val rules = Named_Theorems.get ctxt (if left then left_rules else right_rules);
    fun continuity context =
      let val direct = NO_CONTEXT_TACTIC context (solver context []);
          val unfolded = (case func of Const (name, _) =>
            (case try (Proof_Context.get_thm context) (name ^ "_def") of
              SOME def => Local_Defs.unfold_tac context [def] THEN direct
            | NONE => no_tac)
            | _ => no_tac)
      in unfolded ORELSE direct end;
    val theorem = Goal.prove ctxt [] []
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (original, result)))
      (fn {context, ...} => resolve_tac context rules 1 THEN continuity context);
  in Conv.rewr_conv (Local_Defs.meta_rewrite_rule ctxt theorem) ct end;

fun rec_method rec_names left_rules right_rules solver name_opt ctxt =
  let fun conversion context = Conv.arg_conv
        (rec_conversion rec_names left_rules right_rules solver context)
  in case name_opt of
      NONE => Method.SIMPLE_METHOD' (fn i => fn st =>
        (CONVERSION (Conv.params_conv ~1
          (fn context => Conv.concl_conv ~1 (conversion context)) ctxt) i st
         handle ERROR _ => Seq.empty | Match => Seq.empty | TERM _ => Seq.empty | THM _ => Seq.empty))
    | SOME name => Method.CONTEXT_METHOD (fn _ => fn (context, st) =>
        let val actual = Monad_Source_Context.actual_name context name;
            val old = Proof_Context.get_thms context actual;
            val rewritten = map (Conv.fconv_rule (conversion context)) old;
            val updated = Proof_Context.put_thms false (actual, SOME rewritten) context
        in Seq.single (Seq.Result (updated, st)) end
        handle ERROR _ => Seq.empty | Match => Seq.empty | TERM _ => Seq.empty | THM _ => Seq.empty)
  end;


fun safe_equiv_method safe_name rule ctxt = Method.SIMPLE_METHOD'
  (Subgoal.FOCUS (fn {context, concl, ...} =>
    let
      val (head, args) = strip_comb (HOLogic.dest_Trueprop (Thm.term_of concl));
      val _ = if fst (dest_Const head) = safe_name andalso length args = 3
        then () else raise Match;
      fun same_owner th =
        (case strip_comb (HOLogic.dest_Trueprop (Thm.concl_of th)) of
          (Const (name, _), [_, _, _]) => name = safe_name | _ => false)
        handle TERM _ => false;
      val candidates = filter same_owner (map #2 (Monad_Source_Context.active_facts context));
    in FIRST (map (fn source => resolve_tac context [rule] 1 THEN
        resolve_tac context [source] 2 THEN source_auto_tac context 1) candidates) end
    handle Match => no_tac | TERM _ => no_tac) ctxt);


fun hoare_fix_auto_method hoare_name rec_name fix_name rec_def rule p_name q_name
    argument_type local_value ctxt =
  let
    fun solve context i = Subgoal.FOCUS (fn {context = local_ctxt, concl, ...} =>
      let
        val (head, args) = strip_comb (HOLogic.dest_Trueprop (Thm.term_of concl));
        val _ = if fst (dest_Const head) = hoare_name andalso length args = 3
          then () else raise Match;
        val (program_head, program_args) = strip_comb (nth args 1);
        val name = fst (dest_Const program_head);
        val _ = if length program_args = 4 then () else raise Match;
      in if name = rec_name then
           Local_Defs.unfold_tac local_ctxt [rec_def] THEN solve local_ctxt 1
         else if name <> fix_name then no_tac else
           let
             val argument = List.last program_args;
             val _ = Sign.typ_match (Proof_Context.theory_of local_ctxt)
               (argument_type, fastype_of argument) Vartab.empty;
             fun abstract predicate = Term.lambda argument
               (case local_value of NONE => predicate | SOME (typ, value) =>
                 (Sign.typ_match (Proof_Context.theory_of local_ctxt)
                   (typ, fastype_of value) Vartab.empty; Term.lambda value predicate));
             val pre = abstract (nth args 0);
             val post = abstract (nth args 2);
             val bindings = [((p_name, 0), Thm.cterm_of local_ctxt pre),
               ((q_name, 0), Thm.cterm_of local_ctxt post)];
             val instantiated = Drule.infer_instantiate local_ctxt bindings rule;
           in resolve_tac local_ctxt [instantiated] 1 end
      end handle Match => no_tac | TERM _ => no_tac | TYPE _ => no_tac
        | Type.TYPE_MATCH => no_tac) context i;
  in Method.SIMPLE_METHOD' (solve ctxt) end;


structure Method_Selection = Proof_Data
(
  type T = string option;
  fun init _ = NONE;
);
structure Method_Registry = Theory_Data
(
  type T = string Symtab.table Symtab.table;
  val empty = Symtab.empty;
  fun merge tables = Symtab.join (K (Symtab.merge (op =))) tables;
);
fun select_method_branch branch = Method_Selection.put (SOME branch);
fun short_method_parser short =
  Scan.lift (Scan.repeat (Scan.one (not o Token.is_eof))) >> (fn args => fn ctxt =>
    (case Method_Selection.get ctxt of
       NONE => Method.fail
     | SOME branch =>
         (case Symtab.lookup (Method_Registry.get (Proof_Context.theory_of ctxt)) branch
           |> Option.mapPartial (fn methods => Symtab.lookup methods short) of
            NONE => Method.fail
          | SOME full => Method.method ctxt (Token.make_src (full, Position.none) args) ctxt)));
fun register_methods branch entries lthy =
  let
    val checked = map (fn (short, target) => (short, Method.check_name lthy (target, Position.none))) entries;
    fun register thy = Method_Registry.map (fn registry =>
      let val previous = the_default Symtab.empty (Symtab.lookup registry branch)
      in Symtab.update (branch, fold Symtab.update checked previous) registry end) thy;
    val owner = Context.theory_base_name (Proof_Context.theory_of lthy) ^ "_Methods";
    fun dispatch (short, _) thy =
      let val saved = Sign.naming_of thy
      in thy |> Sign.root_path
        |> Method.setup (Binding.qualify false owner (Binding.name short))
          (short_method_parser short) "Requires an explicitly selected MonadLib method bundle"
        |> Sign.map_naming (K saved) end;
  in lthy |> Local_Theory.background_theory register
    |> Local_Theory.background_theory (fold dispatch checked) end;

end;
