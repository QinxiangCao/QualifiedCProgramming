structure CommonAssertion_Rename =
struct
  datatype item = Ordinary of term | Family of typ * term;
  fun term_of (Ordinary t) = t | term_of (Family (_,t)) = t;
  (* Constants may carry locale operation parameters: inspect the head and
     final logical arguments, never treat Join/Unit as assertion operands. *)
  fun view t = (case strip_comb t of
      (Const (name,_), args) => SOME (name,args) | _ => NONE);
  fun last_two args = (nth args (length args - 2), List.last args);
  val binaries = [@{const_name DerivedNamesSig.sepcon},
    @{const_name DerivedNamesSig.andp}, @{const_name DerivedNamesSig.wand},
    @{const_name DerivedNamesSig.orp}];
  fun collect t = (case view t of
      SOME (name,args) =>
        if member (op =) binaries name andalso length args >= 2 then
          let val (a,b) = last_two args in collect a @ collect b end
        else if name = @{const_name DerivedNamesSig.exp} andalso not (null args) then
          let val f = List.last args in [Family (domain_type (fastype_of f),f)] end
        else if member (op =) [@{const_name DerivedNamesSig.allp},
            @{const_name DerivedNamesSig.emp}, @{const_name DerivedNamesSig.truep}] name then []
        else if name = @{const_name DerivedNamesSig.coq_prop} andalso not (null args)
          then [Ordinary (List.last args)]
        else [Ordinary t]
    | NONE => [Ordinary t]);
  fun goal_items t =
    (case try HOLogic.dest_Trueprop (Logic.strip_assums_concl t) of
      SOME goal => (case view goal of
        SOME (name,args) =>
          if member (op =) [@{const_name DerivedNamesSig.derivable1},
              @{const_name DerivedNamesSig.logic_equiv}] name andalso length args >= 2
          then let val (l,r) = last_two args in SOME (collect l @ collect r) end
          else NONE
      | NONE => NONE)
    | NONE => NONE);

  structure Data = Proof_Data
  (
    type T = (term * term * thm) list;
    fun init _ = [];
  );

  fun define_items items ctxt =
    let
      val rhss = map term_of items;
      val _ = List.app (fn t => ignore (Thm.cterm_of ctxt t)) rhss;
      (* Local definitions cannot contain schematics. Abstract their term
         dependencies, rather than fixing an eExists witness prematurely. *)
      val dependencies = map (fn rhs => map Var (rev (Term.add_vars rhs []))) rhss;
      val closed_rhss = map2 (fn variables => fn rhs => fold_rev Term.lambda variables rhs)
        dependencies rhss;
      val names = Name.variant_list (map #1 (Variable.dest_fixes ctxt))
        (map_index (fn (i,_) => "rename_v" ^ string_of_int i) items);
      val specs = map2 (fn name => fn rhs =>
        ((Binding.name name, NoSyn), ((Binding.name (name ^ "_def"), []), rhs))) names closed_rhss;
      val (defined, ctxt') = Local_Defs.define specs ctxt;
      val triples = map2 (fn ((lhs,(_,th)),variables) => fn rhs =>
        let val applied = fold (fn v => fn eq =>
              Thm.combination eq (Thm.reflexive (Thm.cterm_of ctxt' v))) variables th;
            val reduced = Thm.transitive applied (Thm.beta_conversion true (Thm.rhs_of applied));
        in (list_comb(lhs,variables),rhs,reduced) end) (defined ~~ dependencies) rhss;
    in (map #3 triples, Data.put (triples @ Data.get ctxt) ctxt') end;

  fun restore inner outer st =
    #2 (Local_Defs.export inner outer st)
    |> singleton (Variable.export inner outer);

  (* Ordered folding does not perform unrelated eta contraction: the source
     Intros_R observes explicit lambda binders. *)
  fun fold_conv ctxt def =
    let
      val rule = Thm.symmetric def;
      fun abstraction (Abs _) = true | abstraction _ = false;
      val lhs_abstraction = abstraction (Thm.term_of(Thm.lhs_of rule));
      fun walk inner ct =
        let
          fun descend c = (case Thm.term_of c of
              _ $ _ => Conv.comb_conv (walk inner) c
            | Abs _ => Conv.abs_conv (fn (_,inside)=>walk inside) inner c
            | _ => Conv.all_conv c);
        in if abstraction(Thm.term_of ct)=lhs_abstraction
           then (Conv.rewr_conv rule else_conv descend) ct else descend ct end;
    in walk ctxt end;
  fun fold_thm ctxt defs th = fold (fn def => Conv.fconv_rule (fold_conv ctxt def)) defs th;
  fun fold_goal ctxt defs = EVERY (map (fn def => CONVERSION (fold_conv ctxt def) 1) defs);
  fun head_view ctxt term =
    let val term' = Envir.beta_norm term;
        val next = get_first (fn (_,_,def) =>
          try (Conv.rewr_conv def) (Thm.cterm_of ctxt term')) (Data.get ctxt)
    in case next of NONE=>term' | SOME eq=>
      let val rhs=Thm.term_of(Thm.rhs_of eq)
      in if Term.aconv(term',rhs) then term' else head_view ctxt rhs end end;

  fun rename_with select callback facts (ctxt, st) =
    if Thm.nprems_of st = 0 then Seq.empty
    else
      let
        val (focus, focused) = Subgoal.focus_params ctxt 1 NONE st;
        val base = #context focus;
      in
        (case select (Thm.term_of (#concl focus)) of
          NONE => Seq.single (Seq.Result (ctxt,st))
        | SOME items =>
            let
              val (defs, inner) = define_items items base;
              val folded = fold_goal inner defs focused;
              val callback' = Method.map_source
                (map (Token.map_facts (fn _ => map (fold_thm inner defs)))) callback;
              fun run folded_st =
                (Method.evaluate_runtime callback' inner (map (fold_thm inner defs) facts) (inner,folded_st));
              fun finish (inner', result) =
                let val restored = restore inner' base result
                    val temporary = map (Term.head_of o #1) (take (length items) (Data.get inner));
                    val _ = if exists (Term.exists_subterm (fn t =>
                        exists (fn v => Term.aconv (t,v)) temporary))
                        (Thm.prop_of restored :: Thm.hyps_of restored)
                      then error "temporary definition escaped restoration" else ();
                in TACTIC_CONTEXT ctxt
                  (Subgoal.retrofit base ctxt (#params focus) (#asms focus) 1 restored st) end;
            in Seq.maps (run #> Seq.maps_results finish) folded end)
      end;

  fun rename callback facts state = rename_with goal_items callback facts state;

  (* Rocq match-goal fallback: recoverable callback failure restores the
     original state. Seq.Error and exceptions are deliberately not swallowed.
     In particular the authorized source-tactic-cycle ERROR must propagate:
     treating it as Seq.empty would incorrectly turn a cycle into a no-op. *)
  fun invoke callback facts state =
    (case Seq.pull (rename callback facts state) of
      NONE => Seq.single (Seq.Result state)
    | SOME (result, rest) => Seq.cons result rest);
end;
