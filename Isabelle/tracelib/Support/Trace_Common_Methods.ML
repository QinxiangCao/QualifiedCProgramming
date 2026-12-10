structure Trace_Common_Methods =
struct
open Monad_Source_Context;

type branch = {context: Proof.context, variables: term list,
  leaves: (string * term * int list) list, entries: environment};

fun fresh_name context entries base =
  let
    val reserved = map name_of entries @ maps (fn (a,b) => [a,b]) (Variable.dest_fixes context);
    fun candidate n = if n < 0 then base else base ^ string_of_int n;
    fun choose n = let val name = candidate n in
      if member (op =) reserved name then choose (n+1) else name end;
  in choose ~1 end;

fun freeze original context prop = hd (Variable.export_terms context original [prop]);

fun expand original name rank prop ({context,variables,leaves,entries}: branch) =
  (case prop of
    Const (c,_) $ Abs (hint,T,body) =>
      if c = @{const_name HOL.Ex} then
        let
          val proposed = fresh_name context entries (if hint = "" orelse hint = "_" then "x" else hint);
          val ([actual], context') = Variable.variant_fixes [proposed] context;
          val x = Free (actual,T);
        in expand original name rank (Term.subst_bound (x,body))
          {context=context',variables=variables@[x],leaves=leaves,entries=entries} end
      else atomic original name rank prop {context=context,variables=variables,leaves=leaves,entries=entries}
  | Const (c,_) $ left $ right =>
      if c = @{const_name HOL.conj} then
        let
          val other = fresh_name context entries "H";
          val prepared = entries
            |> update {name=name,rank=rank@[0],reference=Pending (freeze original context (HOLogic.mk_Trueprop left))}
            |> update {name=other,rank=rank@[1],reference=Pending (freeze original context (HOLogic.mk_Trueprop right))};
          val branches = expand original name (rank@[0]) left
            {context=context,variables=variables,leaves=leaves,entries=prepared};
        in maps (expand original other (rank@[1]) right) branches end
      else if c = @{const_name HOL.disj} then
        expand original name rank left {context=context,variables=variables,leaves=leaves,entries=entries} @
        expand original name rank right {context=context,variables=variables,leaves=leaves,entries=entries}
      else atomic original name rank prop {context=context,variables=variables,leaves=leaves,entries=entries}
  | Const (c,_) => if c = @{const_name False} then [] else
      atomic original name rank prop {context=context,variables=variables,leaves=leaves,entries=entries}
  | _ => atomic original name rank prop {context=context,variables=variables,leaves=leaves,entries=entries})
and atomic original name rank prop ({context,variables,leaves,entries}: branch) =
  [{context=context,variables=variables,leaves=leaves@[(name,prop,rank)],
    entries=update {name=name,rank=rank,reference=Pending (freeze original context (HOLogic.mk_Trueprop prop))} entries}: branch];

fun structured (Const (c,_) $ Abs _) = c = @{const_name HOL.Ex}
  | structured (Const (c,_) $ _ $ _) = c = @{const_name HOL.conj} orelse c = @{const_name HOL.disj}
  | structured _ = false;

fun constructor_disjoint context left right =
  let
    val T = fastype_of left;
    val _ = if T = fastype_of right then () else raise Match;
    fun distinct_numbers () =
      let val (A,a) = HOLogic.dest_number left and (B,b) = HOLogic.dest_number right
      in A=B andalso (A = @{typ nat} orelse A = @{typ int}) andalso a<>b end;
    fun distinct_constructors () =
      let
        val Type (name,_) = T;
        val sugar = the (Ctr_Sugar.ctr_sugar_of context name);
        val constructors = map (fst o dest_Const) (#ctrs sugar);
        val (Const (a,_),xs) = strip_comb left;
        val (Const (b,_),ys) = strip_comb right;
      in member (op =) constructors a andalso member (op =) constructors b andalso
        (a<>b orelse (length xs=length ys andalso exists (fn (x,y) => constructor_disjoint context x y) (xs~~ys))) end;
  in (distinct_numbers () handle TERM _ => false) orelse
    (distinct_constructors () handle Match => false | Option.Option => false | TERM _ => false)
  end handle Match => false | TERM _ => false;

fun contradiction context facts =
  let
    val false_const = @{term False};
    fun bool_prop th = try (HOLogic.dest_Trueprop o Thm.prop_of) th;
    fun is_false th = bool_prop th = SOME false_const;
    fun opposite negative positive =
      let val P = the (bool_prop positive)
      in case Thm.prop_of negative of
          Const (c,_) $ (Const (n,_) $ A) =>
            if c = @{const_name Trueprop} andalso n = @{const_name Not} andalso A aconv P
            then SOME (@{thm notE} OF [negative,positive]) else NONE
        | Const (c,_) $ (Const (n,_) $ A $ B) =>
            if c = @{const_name Trueprop} andalso n = @{const_name HOL.implies} andalso
              B aconv false_const andalso A aconv P
            then SOME (@{thm mp} OF [negative,positive]) else NONE
        | Const (c,_) $ A $ B =>
            if c = @{const_name Pure.imp} andalso A aconv HOLogic.mk_Trueprop P andalso
              B aconv HOLogic.mk_Trueprop false_const
            then SOME (Thm.implies_elim negative positive) else NONE
        | _ => NONE
      end handle Option.Option => NONE | THM _ => NONE;
    fun discriminate th =
      let
        val P = the (bool_prop th);
        val (left,right) = HOLogic.dest_eq P;
        val _ = if constructor_disjoint context left right then () else raise Match;
        val clean = Proof_Context.init_global (Proof_Context.theory_of context) |> Variable.declare_term P;
        val rule = Goal.prove clean [] [HOLogic.mk_Trueprop P] (HOLogic.mk_Trueprop false_const)
          (fn {context=ctxt,prems,...} => Method.insert_tac ctxt prems 1 THEN asm_full_simp_tac ctxt 1);
      in SOME (rule OF [th]) end
      handle Match => NONE | Option.Option => NONE | TERM _ => NONE;
  in case find_first is_false facts of
      SOME th => SOME th
    | NONE => (case get_first (fn neg => get_first (opposite neg) facts) facts of
        SOME th => SOME th | NONE => get_first discriminate facts)
  end;

fun existing context entries = map_filter (try (fact_of context)) entries;

fun close_branch original_prop facts context = Subgoal.FOCUS
  (fn {context=ctxt,prems,...} =>
    let
      val active = facts @ filter_out (fn th => Thm.prop_of th aconv original_prop) prems;
    in case contradiction ctxt active of NONE => no_tac
      | SOME impossible => resolve_tac ctxt [@{thm FalseE} OF [impossible]] 1 end) context;

fun my_destruct name _ = Method.CONTEXT_METHOD (fn _ => fn (context,original) =>
  let
    val (selected_entry,selected_fact,base) = selected context name;
    val prop = Thm.prop_of selected_fact;
    val body = try HOLogic.dest_Trueprop prop;
    fun fallback () =
      (case Seq.pull (SELECT_GOAL (close_branch (Logic.mk_term @{term True}) (existing context base) context 1) 1 original) of
        NONE => Seq.single (Seq.Result (context,original))
      | SOME (result,_) => Seq.single (Seq.Result (context,result)));
  in if is_none body orelse not (structured (the body)) then fallback () else
    let
      val branches = expand context (name_of selected_entry) (rank_of selected_entry) (the body)
        {context=context,variables=[],leaves=[],entries=base};
      val ([result_name],extended) = Variable.variant_fixes ["source_destruct_result"] context;
      val result_prop = HOLogic.mk_Trueprop (Free (result_name,HOLogic.boolT));
      fun clause ({variables,leaves,...}: branch) =
        fold_rev Logic.all variables (Logic.list_implies (map (HOLogic.mk_Trueprop o #2) leaves,result_prop));
      val schema = Logic.list_implies (prop :: map clause branches,result_prop);
      val clean = Proof_Context.init_global (Proof_Context.theory_of context) |> Variable.declare_term schema;
      val pure = clean |> Classical.put_claset
        (Classical.claset_of (Proof_Context.init_global @{theory HOL}));
      val proved = Goal.prove pure [] [] schema (fn {context=ctxt,...} => blast_tac ctxt 1);
      val _ = if null (Thm_Deps.all_oracles [proved]) then () else error "Source destruction introduced an oracle dependency";
      val rule = hd (Variable.export extended context [proved]) OF [selected_fact];
      val first = Seq.hd (SELECT_GOAL (resolve_tac context [rule] 1) 1 original);
      val frames = map #entries branches;
      fun close i (st,envs) =
        let val facts = existing context (nth envs (i-1))
        in case Seq.pull (SELECT_GOAL (close_branch prop facts context 1) i st) of
          NONE => (st,envs)
        | SOME (next,_) => (next,take (i-1) envs @ drop i envs) end;
      val (result,environments) = fold close (rev (1 upto length frames)) (first,frames);
      val updated = if null environments then context else
        Proof_Context.update_cases (Monad_Source_Context.cases context environments result) context;
    in Seq.single (Seq.Result (updated,result)) end
  end handle Option.Option => Seq.empty | Match => Seq.empty);

fun split_right rules 0 _ _ = all_tac
  | split_right rules n context i = resolve_tac context rules i THEN split_right rules (n-1) context (i+1);

fun forall_n 0 context i = resolve_tac context [@{thm source_Forall_nil}] i
  | forall_n n context i = resolve_tac context [@{thm source_Forall_cons}] i THEN forall_n (n-1) context (i+1);

end;
