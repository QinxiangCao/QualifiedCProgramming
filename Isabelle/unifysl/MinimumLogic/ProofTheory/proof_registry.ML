(* Executable proof registry: indices are keys, never list offsets. *)
structure Unifysl_Proof_Registry =
struct
  type entry = {kind: term, index: int, local_name: string, rule: thm};
  fun key kind n = fst (dest_Const kind) ^ ":" ^ Int.toString n;
  fun same ({local_name=a,rule=r,...}:entry, {local_name=b,rule=s,...}:entry) =
    a=b andalso Thm.eq_thm_prop (r,s);
  structure Data = Generic_Data
  (
    type T = entry Symtab.table;
    val empty = Symtab.empty;
    val merge = Symtab.merge same;
  );

  fun lookup ctxt kind n = Symtab.lookup (Data.get (Context.Proof ctxt)) (key kind n);
  fun entries ctxt = map #2 (Symtab.dest (Data.get (Context.Proof ctxt)));

  fun register rule marker context =
    let
      val ctxt = Context.proof_of context;
      val (kind,value,n) = the (Register_Typeclass.dest_entry marker);
      val (_,args) = strip_comb value;
      val local_name = HOLogic.dest_string (hd args);
      val recorded_name = HOLogic.dest_string (nth args 1);
      val global = Proof_Context.init_global (Proof_Context.theory_of ctxt);
      val actual = singleton (Proof_Context.export ctxt global) rule;
      val _ = if Long_Name.base_name (fst (Thm.get_name_hint rule)) = recorded_name then ()
        else error ("Registry payload does not match theorem: " ^ recorded_name);
      val entry = {kind=kind,index=n,local_name=local_name,rule=actual};
      val old = Symtab.lookup (Data.get context) (key kind n);
      val _ = (case old of NONE => () | SOME e =>
        if same (e,entry) then () else error ("Conflicting registration: " ^ key kind n));
    in Data.map (Symtab.update (key kind n,entry)) context end;

  fun conversion_command ((((binding,raw_kind),n),local_name),rule_name) lthy =
    let
      val global = Proof_Context.init_global (Proof_Context.theory_of lthy);
      val rule = Global_Theory.get_thm (Proof_Context.theory_of lthy) rule_name;
      val kind = Syntax.read_term global raw_kind;
      val value = @{term "ProofRegistration.ProofRegistration_ext :: string => string => unit => ProofRegistration"} $
        HOLogic.mk_string local_name $ HOLogic.mk_string (Long_Name.base_name rule_name) $ @{term "()"};
      val predicate = Const (@{const_name RegisterClass}, fastype_of kind -->
        @{typ ProofRegistration} --> HOLogic.natT --> HOLogic.boolT);
      val prop = HOLogic.mk_Trueprop (predicate $ kind $ value $ HOLogic.mk_number HOLogic.natT n);
      val marker = Goal.prove global [] [] prop (fn {context,...} =>
        resolve_tac context [@{thm RegisterClass_intro}] 1);
      val family = Long_Name.base_name (fst (dest_Const kind));
      val collection = Named_Theorems.check global
        (unsuffix "_reg_token" family ^ "_instances", Position.none);
      fun background thy =
        let val ([named],thy')=Global_Theory.add_thms [((binding,marker),[])] thy
        in Context.theory_map
          (Named_Theorems.add_thm @{named_theorems register_class} named #>
           register rule named #> Named_Theorems.add_thm collection rule) thy' end;
    in Local_Theory.background_theory background lthy end;

  val _ = Outer_Syntax.local_theory @{command_keyword register_conversion}
    "register source metadata and an actual conversion theorem at its explicit index"
    (Parse.binding -- Parse.term -- Parse.nat -- Parse.name -- Parse.name >> conversion_command);

  (* Discharge every premise, backtracking over available proved facts only.
     Never turn an unresolved premise into a new assumption. *)
  val derive = Register_Typeclass.pose_proof_instance_as;

  fun pose ctxt facts kind n =
    (case lookup ctxt kind n of
      NONE => error ("Unregistered proof index: " ^ key kind n)
    | SOME ({local_name,rule,...}:entry) =>
        Option.map (pair local_name) (derive ctxt facts rule));

  (* Missing entry stops iteration. Present but unavailable entry is a no-op
     and does not prevent a later registration from being tried. *)
  fun collect ctxt facts kind n =
    (case lookup ctxt kind n of
      NONE => []
    | SOME _ =>
        (case pose ctxt facts kind n of
          NONE => collect ctxt facts kind (n+1)
        | SOME (name,th) => (name,th)::collect ctxt (facts@[th]) kind (n+1)));

  fun available ctxt supplied = supplied @ Assumption.all_prems_of ctxt @
    maps #2 (Facts.dest_static false
      [Global_Theory.facts_of (Proof_Context.theory_of ctxt)] (Proof_Context.facts_of ctxt));

  fun indexed_method kind n ctxt = METHOD (fn supplied =>
    Subgoal.FOCUS (fn {context,prems,...} =>
      (case lookup context kind n of NONE => no_tac | SOME _ =>
        (case pose context (available context (supplied@prems)) kind n of
          NONE => all_tac
        | SOME (_,th) => Method.insert_tac context [th] 1))) ctxt 1);

  (* Isar adapter: a real persistent named fact, not a fabricated premise. *)
  fun pose_command (raw_kind,n) state =
    let
      val ctxt = Proof.context_of state;
      val kind = Syntax.read_term ctxt raw_kind;
      val facts = available ctxt (the_default [] (try Proof.the_facts state));
    in
      (case pose ctxt facts kind n of
        NONE => state
      | SOME (base,th) =>
          let
            fun fresh i =
              let val name=base ^ (if i=0 then "" else Int.toString i)
              in if can (Proof_Context.get_thms ctxt) name then fresh (i+1) else name end;
          in Proof.note_thmss [((Binding.name (fresh 0),[]),[([th],[])])] state end)
    end;

  val _ = Outer_Syntax.command @{command_keyword pose_registered}
    "derive the indexed conversion and retain its source local fact name"
    (Parse.term -- Parse.nat >> (Toplevel.proof o pose_command));

  fun instantiate ctxt args th =
    Drule.infer_instantiate ctxt (map (fn (n,t) => ((n,0),Thm.cterm_of ctxt t)) args) th;

  fun infer_pair head facts =
    get_first (fn th =>
      (case strip_comb (HOLogic.dest_Trueprop (Thm.concl_of th)) of
        (Const (name,_),[a,b]) => if Long_Name.base_name name=head then SOME (a,b) else NONE
      | _ => NONE) handle TERM _ => NONE) facts;

  fun infer_deduction facts = get_first (fn th =>
    (case strip_comb (HOLogic.dest_Trueprop (Thm.concl_of th)) of
      (Const (name,_),[a,_,b]) =>
        if Long_Name.base_name name="ProvableFromDerivable1" then SOME (a,b) else NONE
    | _ => NONE) handle TERM _ => NONE) facts;

  fun seed ctxt mode explicit facts =
    let
      val pair = (case explicit of SOME ab => ab | NONE =>
        (case (if mode="D12P" then infer_deduction facts else
          infer_pair (if mode="D2P" then "MinimumSequentCalculus"
                         else "MinimumAxiomatization") facts) of
          SOME ab => ab
        | NONE => error "Cannot select source operations; supply the two explicit operation terms"));
      val (a,b)=pair;
      val (kind,bindings,rule) =
        (case mode of
          "P2D" => (@{term P2D_reg_token}, [("impp",a),("provable",b)],
            @{thm MinimumProvable_Operations.Provable2Derivable_Normal})
        | "D2P" => (@{term D2P_reg_token}, [("derivable",b)],
            @{thm Derivable.Derivable2Provable_Normal})
        | "D12P" => (@{term D12P_reg_token}, [("impp",a),("derivable1",b)],
            @{thm MinimumDerivable1_Operations.Derivable12Provable_Normal})
        | "P2D1" => (@{term P2D1_reg_token}, [("impp",a),("provable",b)],
            @{thm MinimumProvable_Operations.Provable2Derivable1_Normal})
        | "P2E" => (@{term P2E_reg_token}, [("impp",a),("provable",b)],
            @{thm MinimumProvable_Operations.Provable2Equiv_Normal})
        | _ => error "Unknown conversion family");
    in (kind, instantiate ctxt bindings rule) end;

  fun add_method mode explicit ctxt = METHOD (fn supplied =>
    Subgoal.FOCUS (fn {context,prems,...} =>
      let
        val facts=available context (supplied@prems);
        val selected=if mode="AUTO" then
            (if is_some (infer_pair "MinimumSequentCalculus" facts) then "D2P" else "D12P")
          else mode;
        val (kind,initial)=seed context selected explicit facts;
        val generated=collect context (facts@[initial]) kind 0;
      in Method.insert_tac context (initial::map #2 generated) 1 end) ctxt 1);
end;
