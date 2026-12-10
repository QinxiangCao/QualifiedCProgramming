(* Checked equality conversions: never run an ambient simp set or alter premises. *)
structure CommonAssertion_Rewrite =
struct
  (* Authorized source-divergence boundary, 2026-09-12. Keep context fixed
     across iterations. Do not compare proof terms (which grow on a cycle),
     and do not erase changing flex-flex or sort constraints. *)
  fun same_state (a,b) =
    Term.aconv (Thm.full_prop_of a, Thm.full_prop_of b) andalso
    eq_list Term.aconv (Thm.hyps_of a, Thm.hyps_of b) andalso
    eq_list (fn ((a,b),(c,d)) => Term.aconv (a,c) andalso Term.aconv (b,d))
      (Thm.tpairs_of a, Thm.tpairs_of b) andalso
    Thm.shyps_of a = Thm.shyps_of b;

  fun guarded_repeat label step initial =
    let
      fun loop seen st =
        (case Seq.pull (Seq.filter (fn next => not (same_state (st,next))) (step st)) of
          NONE => Seq.single st
        | SOME (next,_) =>
            (case find_index (fn old => same_state (old,next)) seen of
              ~1 => loop (next :: seen) next
            | distance => error ("source-tactic-cycle [" ^ label ^ "] period=" ^
                string_of_int (distance + 1) ^
                ": repeated proof state; invocation rolled back")));
    in loop [initial] initial end;

  fun first_subterm rule ctxt ct =
    (Conv.rewr_conv rule else_conv
    Conv.fun_conv (first_subterm rule ctxt) else_conv
    Conv.arg_conv (first_subterm rule ctxt)) ct;

  fun prepared rules = map (fn th => th RS @{thm eq_reflection})
    (filter (fn th => Thm.nprems_of th = 0) rules);
  fun focus f ctxt = Subgoal.FOCUS (fn {context,...} => f context) ctxt 1;
  fun once rules ctxt = focus (fn inner => CONVERSION
    (Conv.concl_conv ~1 (Conv.first_conv (map (fn rule => first_subterm rule inner) (prepared rules)))) 1) ctxt;
  fun repeat rules ctxt = guarded_repeat "assertion-rewrite" (once rules ctxt);
  fun tt ctxt = repeat [@{thm qcp_tt_left}] ctxt THEN repeat [@{thm qcp_tt_right}] ctxt;
  fun assoc ctxt = repeat [@{thm qcp_and_assoc}] ctxt;
  fun sep_assoc ctxt = repeat (Named_Theorems.get ctxt @{named_theorems common_sep_assoc}) ctxt;
  fun pure_lift ctxt = repeat [@{thm qcp_pure_sep_left},@{thm qcp_pure_sep_right},@{thm qcp_sep_pure}] ctxt;
  fun split_prepare ctxt = repeat [@{thm qcp_or_sep_left}] ctxt THEN repeat [@{thm qcp_or_sep_right}] ctxt;
  fun instantiate ctxt witness rule = Drule.infer_instantiate ctxt
    [(("witness",0), Thm.cterm_of ctxt witness)] rule;

  val and_name = @{const_name DerivedNamesSig.andp};
  val sep_name = @{const_name DerivedNamesSig.sepcon};
  val or_name = @{const_name DerivedNamesSig.orp};
  val exp_name = @{const_name DerivedNamesSig.exp};
  fun named name t = (case Term.head_of t of Const (n,_) => n=name | _ => false);
  fun binary name t = (case strip_comb t of
      (Const (n,_),args) => if n=name andalso length args >= 2
        then SOME (nth args (length args-2),List.last args) else NONE
    | _ => NONE);
  fun rebuild t a b = let val (h,args)=strip_comb t
    in list_comb (h,take (length args-2) args @ [a,b]) end;
  fun nodes t = t :: (case t of f $ x => nodes f @ nodes x | _ => []);
  fun pure t = named @{const_name DerivedNamesSig.coq_prop} t;
  fun emp t = named @{const_name DerivedNamesSig.emp} t;
  fun equation rules ctxt t = get_first (fn r => try (Conv.rewr_conv r) (Thm.cterm_of ctxt t)) (prepared rules);
  fun exact_tree eq ct =
    if Term.aconv (Thm.term_of ct, Thm.term_of (Thm.lhs_of eq)) then eq
    else (case Thm.term_of ct of _ $ _ => Conv.comb_conv (exact_tree eq) ct | _ => Conv.all_conv ct);
  fun rewrite_eq eq = CONVERSION (Conv.concl_conv ~1 (exact_tree eq)) 1;
  fun rewrite_term rules ctxt t = (case equation rules ctxt t of SOME eq => rewrite_eq eq | NONE => no_tac);
  fun conclusion st = HOLogic.dest_Trueprop (Logic.strip_assums_concl (Thm.term_of (Thm.cprem_of st 1)));
  fun changed tac st = Seq.filter (fn out => not (same_state (st,out))) (tac st);
  fun candidates select ctxt st =
    if Thm.nprems_of st=0 then no_tac st else
      FIRST (map_filter select (nodes (conclusion st))) st;
  fun by_rules rules ctxt = candidates (fn t => Option.map rewrite_eq (equation rules ctxt t)) ctxt;
  fun easy ctxt = tt ctxt THEN assoc ctxt THEN pure_lift ctxt;

  fun admissible p t = Term.aconv (p,t) orelse
    (case binary and_name t of SOME (a,b) => admissible p a orelse admissible p b
     | NONE => (case binary sep_name t of SOME (a,b) => admissible p a orelse admissible p b | NONE => false));
  fun lift_once conjunction p ctxt st =
    (case binary @{const_name DerivedNamesSig.derivable1} (conclusion st) of
      NONE => no_tac st
    | SOME (lhs,rhs) =>
        let
          val name = if conjunction then and_name else sep_name;
          val comm = if conjunction then [@{thm qcp_and_comm}]
            else Named_Theorems.get ctxt @{named_theorems common_sep_comm};
          val swap = if conjunction then [@{thm qcp_and_swap}]
            else Named_Theorems.get ctxt @{named_theorems common_sep_swap};
          fun starts extra t = if extra then conjunction andalso
            (case binary sep_name t of SOME (a,_) => Term.aconv (p,a) | NONE => false)
            else Term.aconv (p,t);
          fun move mode t = (case binary name t of
              SOME (_,r) => if (if mode mod 2 = 0 then starts (mode>=2) r else
                  (case binary name r of SOME (a,_) => starts (mode>=2) a | NONE => false))
                then Option.map rewrite_eq (equation (if mode mod 2 = 0 then comm else swap) ctxt t) else NONE
            | NONE => NONE);
          fun side t = maps (fn mode => map_filter (move mode) (nodes t))
            (if conjunction then [0,1,2,3] else [0,1]);
        in FIRST (side rhs @ side lhs) st end);
  fun lift_prime conjunction p ctxt = lift_once conjunction p ctxt THEN
    guarded_repeat "assertion-lift" (lift_once conjunction p ctxt);
  fun sep_lift p ctxt =
    let fun phase left st = (case binary @{const_name DerivedNamesSig.derivable1} (conclusion st) of
          SOME (a,b) => if admissible p (if left then a else b)
            then (lift_prime false p ctxt ORELSE all_tac) st else all_tac st
        | NONE => all_tac st)
    in phase true THEN phase false end;
  fun and_lift p ctxt = easy ctxt THEN (sep_lift p ctxt ORELSE all_tac) THEN lift_prime true p ctxt;

  (* A one-way entailment rewrite is valid only at negative assertion occurrences.
     Unknown operators and object-level binders are not traversed. *)
  fun negative_nodes positive t =
    (if positive then [] else [t]) @
    (case strip_comb t of
      (Const (n,_),args) =>
        if member (op =) [and_name,sep_name,or_name,@{const_name HOL.conj},@{const_name HOL.disj}] n andalso length args>=2
        then let val a=nth args (length args-2);val b=List.last args
          in negative_nodes positive a @ negative_nodes positive b end
        else if member (op =) [@{const_name DerivedNamesSig.derivable1},
            @{const_name DerivedNamesSig.wand},@{const_name DerivedNamesSig.impp},@{const_name HOL.implies}] n andalso length args>=2
        then let val a=nth args (length args-2);val b=List.last args
          in negative_nodes (not positive) a @ negative_nodes positive b end
        else []
    | _ => []);
  fun negative_rewrite rules ctxt st =
    let val terms=negative_nodes true (conclusion st)
        (* Unlike equality rewriting, do not replace a positive occurrence of
           the same expression elsewhere in the goal. *)
        fun conv positive eq ct =
          let val t=Thm.term_of ct in
            if not positive andalso Term.aconv(t,Thm.term_of(Thm.lhs_of eq)) then eq
            else (case strip_comb t of
              (Const(n,_),args) =>
                if member (op =) [and_name,sep_name,or_name,@{const_name HOL.conj},@{const_name HOL.disj}] n andalso length args>=2
                then Conv.binop_conv (conv positive eq) ct
                else if member (op =) [@{const_name DerivedNamesSig.derivable1},@{const_name DerivedNamesSig.wand},
                    @{const_name DerivedNamesSig.impp},@{const_name HOL.implies}] n andalso length args>=2
                then Conv.combination_conv (Conv.arg_conv (conv (not positive) eq)) (conv positive eq) ct
                else Conv.all_conv ct
            | _ => Conv.all_conv ct) end;
    in FIRST (map_filter (fn t => Option.map (fn eq =>
         CONVERSION (Conv.arg_conv (conv true eq)) 1) (equation rules ctxt t)) terms) st end;

  fun complex_step ctxt st =
    if Thm.nprems_of st=0 then no_tac st else let
      val terms=nodes (conclusion st);
      fun rules rs = by_rules rs ctxt;
      fun two inner outer first second = (case equation first ctxt inner of NONE => no_tac
        | SOME eq => rewrite_eq eq THEN rewrite_term second ctxt
            (rebuild outer (Thm.term_of (Thm.rhs_of eq)) (snd (the (binary and_name outer)))));
      val first = map_filter (fn t => case binary and_name t of
        SOME(l,r) => if named sep_name l then SOME(and_lift r ctxt) else NONE | NONE=>NONE) terms;
      val emp_right = map_filter (fn t => case binary sep_name t of SOME(_,r) => if emp r
        then SOME(rewrite_term (Named_Theorems.get ctxt @{named_theorems common_sep_emp}) ctxt t) else NONE | NONE=>NONE) terms;
      val emp_left = map_filter (fn t => case binary sep_name t of SOME(l,_) => if emp l
        then SOME(rewrite_term (Named_Theorems.get ctxt @{named_theorems common_sep_emp}) ctxt t) else NONE | NONE=>NONE) terms;
      val pure_assoc = map_filter (fn t => case binary and_name t of
        SOME(l,_) => (case binary and_name l of SOME(p,_) => if pure p then SOME(rewrite_term [@{thm qcp_and_assoc}] ctxt t) else NONE | NONE=>NONE)
        | NONE=>NONE) terms;
      val pure_and_right = map_filter (fn t => case binary and_name t of
        SOME(l,_) => (case binary and_name l of SOME(_,p) => if pure p then
          SOME(two l t [@{thm qcp_and_comm}] [@{thm qcp_and_assoc}]) else NONE | NONE=>NONE) | NONE=>NONE) terms;
      val pure_sep_right = map_filter (fn t => case binary sep_name t of
        SOME(l,r) => (case binary and_name l of SOME(_,p) => if pure p then
          (case equation [@{thm qcp_and_comm}] ctxt l of SOME eq =>
            SOME(rewrite_eq eq THEN rewrite_term [@{thm qcp_pure_sep_left}] ctxt (rebuild t (Thm.term_of(Thm.rhs_of eq)) r)) | NONE=>NONE)
          else NONE | NONE=>NONE) | NONE=>NONE) terms;
      val pure_left_comm = map_filter (fn t => case binary sep_name t of SOME(l,_) =>
        if pure l then SOME(rewrite_term (Named_Theorems.get ctxt @{named_theorems common_sep_comm}) ctxt t) else NONE | NONE=>NONE) terms;
      val exps = map_filter (fn t => if named exp_name t andalso length (snd (strip_comb t)) = 1
        then SOME((and_lift t ctxt ORELSE all_tac) THEN (sep_lift t ctxt ORELSE all_tac)) else NONE) terms;
      val steps=first @ emp_right @ emp_left @
        pure_assoc @ [rules [@{thm qcp_pure_sep_left}]] @ pure_and_right @ pure_sep_right @
        [rules [@{thm qcp_pure_sep_right}], rules [@{thm qcp_sep_pure}]] @ pure_left_comm @
        [rules [@{thm qcp_exp_and}],rules [@{thm qcp_exp_sep}]] @ exps @
        [negative_rewrite [@{thm qcp_or_sep_left}] ctxt, negative_rewrite [@{thm qcp_or_sep_right}] ctxt];
    in FIRST (map changed steps) st end;
  fun complex ctxt = focus (fn inner => guarded_repeat "asrt_complex_simpl" (complex_step inner)) ctxt;
  fun pure_simpl ctxt = easy ctxt THEN complex ctxt;
  fun pure_intro_step ctxt st =
    if Thm.nprems_of st=0 then no_tac st else
    (case binary @{const_name DerivedNamesSig.derivable1} (conclusion st) of
      SOME(lhs,_) => (case binary and_name lhs of
        SOME(p,_) => if pure p then resolve_tac ctxt [@{thm qcp_pure_intro}] 1 st else no_tac st
      | NONE=>no_tac st) | NONE=>no_tac st);
  fun pure_intros ctxt = pure_simpl ctxt THEN
    guarded_repeat "pureIntros_without_rename" (pure_intro_step ctxt)
    THEN sep_assoc ctxt;

  (* Source dispatch selects one head/type group, never an ambient simp set. *)
  fun poly_unfold rules ctxt = focus (fn inner => fn st =>
    let
      val types = ["FET_bool","FET_int","FET_char","FET_int64","FET_short",
        "FET_uint","FET_uchar","FET_uint64","FET_int128","FET_uint128",
        "FET_ushort","FET_float","FET_double","FET_long_double","FET_ptr"];
      fun rule_size rule = length (snd (strip_comb (Thm.term_of
        (Thm.lhs_of (rule RS @{thm eq_reflection})))));
      fun selected head offset total ty t = (case strip_comb t of
        (Const(n,_),args) => n=head andalso length args>offset andalso length args<=total andalso
          (case nth args offset of Const(c,_) => Long_Name.base_name c=ty | _ => false)
      | _ => false);
      fun entry (rule,arity) =
        let val lhs = Thm.term_of (Thm.lhs_of (rule RS @{thm eq_reflection}));
            val head = fst (dest_Const (Term.head_of lhs))
        in map (fn ty => (rule, selected head (rule_size rule-arity) (rule_size rule) ty)) types end;
      val choice = find_first (fn (_,matches) => exists matches (nodes (conclusion st)))
        (maps entry rules);
      fun ss ctxt = put_simpset HOL_basic_ss ctxt addsimps
        (@{thms front_end_type.simps front_end_type_value.simps prod.case});
      fun unfold_function rule 0 ctxt ct =
            (Conv.rewr_conv (rule RS @{thm eq_reflection}) then_conv Simplifier.rewrite (ss ctxt)) ct
        | unfold_function rule n ctxt ct =
            let val t = Thm.term_of ct;
                val T = domain_type (fastype_of t);
                val expanded = Abs ("store_argument",T,Term.incr_boundvars 1 t $ Bound 0);
                val eta = Thm.symmetric (Thm.eta_conversion (Thm.cterm_of ctxt expanded));
                val body = Conv.abs_conv (fn (_,inner') => unfold_function rule (n-1) inner')
                  ctxt (Thm.rhs_of eta);
                val result = Thm.transitive eta body;
            in Thm.transitive result (Thm.eta_conversion (Thm.rhs_of result)) end;
      fun walk rule matches ct =
        if matches (Thm.term_of ct) then
          unfold_function rule (rule_size rule-length(snd(strip_comb(Thm.term_of ct)))) inner ct
        else (case Thm.term_of ct of _ $ _ => Conv.comb_conv (walk rule matches) ct
          | _ => Conv.all_conv ct);
    in case choice of NONE => all_tac st
      | SOME(rule,matches) => CONVERSION (Conv.concl_conv ~1 (walk rule matches)) 1 st
    end) ctxt;
  fun poly ctxt = poly_unfold
    [(@{thm DerivedPred_Operations_Internal.typed_poly_store_def},3),
     (@{thm DerivedPred_Operations_Internal.poly_store_def},3),
     (@{thm SimpleC_Arch_Operations.poly_undef_store_def},2)] ctxt;

  fun unfold_goal ctxt = focus (fn inner => fn st =>
    (case conclusion st of Const(name,_) =>
      if member (op =) [@{const_name True}, @{const_name False}] name then all_tac st
      else (case try (Proof_Context.get_thms inner) (name ^ "_def") of
        NONE => all_tac st
      | SOME rules => (once rules inner ORELSE all_tac) st)
    | _ => all_tac st)) ctxt;

  (* The default Rocq auto search has depth 5. This closed core does not
     pretend to import the source's domain-specific hint database. *)
  fun core_auto ctxt =
    let
      val defs = map #3 (CommonAssertion_Rename.Data.get ctxt);
      val assumptions = map (CommonAssertion_Rename.fold_thm ctxt defs) (Assumption.all_prems_of ctxt);
      val rules = assumptions @ @{thms FalseE TrueI refl conjI impI notI iffI disjI1 disjI2};
      fun search 0 i = assume_tac ctxt i
        | search n i = assume_tac ctxt i APPEND
            eresolve_tac ctxt [@{thm FalseE}] i APPEND
            ((resolve_tac ctxt rules THEN_ALL_NEW search (n-1)) i);
    in SELECT_GOAL (SOLVE (search 5 1)) 1 end;

  fun spatial_member p t = Term.aconv(p,t) orelse
    (case binary sep_name t of SOME(a,b) => spatial_member p a orelse spatial_member p b | NONE=>false);
  fun sep_cancel ctxt =
    let
      fun goal st = if Thm.nprems_of st=0 then NONE else
        binary @{const_name DerivedNamesSig.derivable1} (conclusion st);
      fun refl st = (case goal st of SOME(a,b) => if Term.aconv(a,b)
          then resolve_tac ctxt [@{thm qcp_automation_derivable1_refl}] 1 st else no_tac st
        | NONE=>no_tac st);
      fun common st = (case goal st of SOME(a,b) =>
        (case (binary sep_name a,binary sep_name b) of
          (SOME(x,_),SOME(y,_)) => if Term.aconv(x,y) then
            (resolve_tac ctxt [@{thm qcp_automation_sepcon_mono}] 1 THEN refl) st else no_tac st
        | _=>no_tac st) | NONE=>no_tac st);
      fun atom p = sep_lift p ctxt THEN (refl ORELSE common ORELSE
        (fn st => case goal st of SOME(a,b) =>
          (case binary sep_name b of SOME(x,_) => if Term.aconv(p,a) andalso Term.aconv(p,x)
            then resolve_tac ctxt (Named_Theorems.get ctxt @{named_theorems common_cancel_emp}) 1 st
            else no_tac st | NONE=>no_tac st) | NONE=>no_tac st));
      fun walk p = (case binary sep_name p of
          SOME(x,rest) => ((fn st => case goal st of SOME(_,rhs) =>
              if spatial_member x rhs then (sep_lift x ctxt THEN common THEN walk rest) st
              else no_tac st | NONE=>no_tac st) ORELSE walk rest)
        | NONE => atom p) ORELSE all_tac;
      fun run st = (case goal st of NONE=>no_tac st | SOME(lhs,rhs) =>
        (refl ORELSE (common THEN run) ORELSE
          (if named exp_name rhs then all_tac else walk lhs)) st);
    in run end;

  fun solve_auto proposition ctxt =
    let val defs = map #3 (filter (fn (lhs,_,_) => Term.aconv(lhs,proposition))
          (CommonAssertion_Rename.Data.get ctxt))
    in (Local_Defs.unfold_tac ctxt defs THEN core_auto ctxt) ORELSE all_tac end;

  fun and_cancel ctxt =
    let
      fun goal st = if Thm.nprems_of st=0 then NONE else
        binary @{const_name DerivedNamesSig.derivable1} (conclusion st);
      fun refl st = (case goal st of SOME(a,b) => if Term.aconv(a,b)
        then resolve_tac ctxt [@{thm qcp_automation_derivable1_refl}] 1 st else no_tac st
        | NONE=>no_tac st);
      fun common st = (case goal st of SOME(a,b) =>
        (case (binary and_name a,binary and_name b) of (SOME(x,_),SOME(y,_)) =>
          if Term.aconv(x,y) then (resolve_tac ctxt [@{thm qcp_and_mono}] 1 THEN refl) st
          else no_tac st | _=>no_tac st) | NONE=>no_tac st);
      fun walk p = (case binary and_name p of SOME(x,rest) =>
          ((and_lift x ctxt THEN common THEN walk rest) ORELSE walk rest)
        | NONE => resolve_tac ctxt [@{thm qcp_automation_derivable1_refl}] 1 ORELSE
            resolve_tac ctxt [@{thm qcp_and_elim_left}] 1 ORELSE
            resolve_tac ctxt [@{thm qcp_and_elim_right}] 1 ORELSE sep_cancel ctxt);
      fun structural st = (case goal st of NONE=>no_tac st | SOME(_,rhs) =>
        (refl ORELSE (common THEN structural) ORELSE walk rhs) st);
      fun pure_value t = List.last (snd (strip_comb t));
      fun solve p i st = SELECT_GOAL (solve_auto (pure_value p) ctxt) i st;
      fun run i = SELECT_GOAL (pure_simpl ctxt THEN inspect) i
      and inspect st = (case goal st of NONE=>no_tac st | SOME(lhs,rhs) =>
        if named or_name lhs orelse named or_name rhs then all_tac st
        else let
          val left = map (fn p => (and_lift p ctxt ORELSE all_tac) THEN
            resolve_tac ctxt [@{thm qcp_pure_intro}] 1 THEN run 1) (filter pure (nodes lhs));
          val right = map (fn p => (and_lift p ctxt ORELSE all_tac) THEN
            ((resolve_tac ctxt [@{thm qcp_pure_right}] THEN_ALL_NEW
              (fn i => if i=1 then run i else solve p i)) 1)) (filter pure (nodes rhs));
          val is_false = pure lhs andalso Term.aconv
            (CommonAssertion_Rename.head_view ctxt (pure_value lhs), @{term False});
          val endings =
            (if is_false then [resolve_tac ctxt [@{thm qcp_false_goal}] 1] else []) @
            (if pure lhs andalso pure rhs then
              [resolve_tac ctxt [@{thm qcp_pure_imply}] 1 THEN solve rhs 1] else []) @
            (if pure rhs then [resolve_tac ctxt [@{thm qcp_pure_goal}] 1 THEN solve rhs 1] else []) @
            (if pure lhs then [resolve_tac ctxt [@{thm qcp_pure_antecedent}] 1 THEN run 1] else []) @
            (if named @{const_name DerivedNamesSig.truep} rhs then
              [resolve_tac ctxt [@{thm qcp_true_goal}] 1] else []) @ [structural];
        in FIRST (left @ right @ endings) st end);
    in run 1 end;
  fun pure_tree t = pure t orelse
    (case binary and_name t of SOME(a,b)=>pure_tree a andalso pure_tree b | NONE=>false);
  fun no_pure_tree t = not(pure t) andalso
    (case binary and_name t of SOME(a,b)=>no_pure_tree a andalso no_pure_tree b
    | NONE=>(case binary sep_name t of SOME(a,b)=>no_pure_tree a andalso no_pure_tree b | NONE=>true));
  fun split_mixed ctxt st =
    if Thm.nprems_of st=0 then no_tac st else
    (case binary @{const_name DerivedNamesSig.derivable1} (conclusion st) of
      SOME(_,rhs)=>(case binary and_name rhs of SOME(a,b)=>
        if pure_tree a andalso no_pure_tree b then
          resolve_tac ctxt [@{thm qcp_automation_split_pure_spatial}] 1 st
        else if pure_tree b andalso no_pure_tree a then
          (case equation [@{thm qcp_and_comm}] ctxt rhs of NONE=>no_tac st | SOME eq=>
            (CONVERSION (Conv.concl_conv ~1 (first_subterm eq ctxt)) 1 THEN
              resolve_tac ctxt [@{thm qcp_automation_split_pure_spatial}] 1) st)
        else no_tac st | NONE=>no_tac st)
    | NONE=>no_tac st);
  fun split_pures ctxt =
    let fun step i = SUBGOAL (fn (g,_) =>
          case binary @{const_name DerivedNamesSig.derivable1}
            (HOLogic.dest_Trueprop (Logic.strip_assums_concl g)) of
            SOME(_,rhs)=>(case binary and_name rhs of SOME(a,b)=>
              if pure_tree a andalso pure_tree b then resolve_tac ctxt [@{thm qcp_and_split}] i
              else no_tac | NONE=>no_tac)
          | NONE=>no_tac) i
    in SELECT_GOAL (REPEAT_DETERM (FIRSTGOAL step)) 1 end;
end;
