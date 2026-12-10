structure Trace_Fixedpoint_Methods =
struct

fun specification rule logical_type definition context = Method.SIMPLE_METHOD'
  (fn i =>
    let
      val variables = Term.add_tvars (Thm.prop_of @{thm refinement_Hoare_intro}) [];
      val variable = the (find_first (fn ((name,_),_) => name="l" orelse name="'l") variables);
      val specialized = Thm.instantiate
        (TVars.make [(variable,Thm.ctyp_of context logical_type)],Vars.empty)
        @{thm refinement_Hoare_intro};
      val (head,_) = strip_comb definition;
      val name = fst (dest_Const head);
      val definitions = [Proof_Context.get_thm context (name ^ "_def"),
        @{thm SetsFixedpoints_Operations.Rec_def}];
      val expanded = Local_Defs.unfold context definitions rule;
    in SELECT_GOAL (resolve_tac context [specialized] 1 THEN
      Local_Defs.unfold_tac context definitions THEN resolve_tac context [expanded] 1
      THEN TRY (Monad_Methods.source_auto_tac context 1)) i end
    handle Option.Option => no_tac | TERM _ => no_tac);

fun unfold_Forall name _ = Method.CONTEXT_METHOD (fn _ => fn (context,state) =>
  let
    val (entry,fact,entries) = Monad_Source_Context.selected context name;
    fun collect theorem =
      let
        val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.concl_of theorem));
        val _ = if fst (dest_Const head) = @{const_name list_all} andalso length args=2
          then () else raise Match;
      in case List.last args of
          Const (c,_) => if c = @{const_name Nil} then [] else raise Match
        | Const (c,_) $ _ $ _ => if c = @{const_name Cons} then
            (@{thm source_Forall_head} OF [theorem]) ::
            collect (@{thm source_Forall_tail} OF [theorem]) else raise Match
        | _ => raise Match end;
    val heads = collect fact;
    fun store (index,theorem) (ctxt,environment) =
      let
        val name = Trace_Common_Methods.fresh_name ctxt environment "IHa";
        val normalized = Local_Defs.unfold ctxt
          @{thms refinement_Hoare_iff monad_sat_funcspec_def} theorem
          |> Object_Logic.rulify ctxt;
        val ctxt' = Proof_Context.put_thms false (name,SOME [normalized]) ctxt;
        val fresh = {name=name,rank=Monad_Source_Context.rank_of entry @ [index],
          reference=Monad_Source_Context.Existing name};
      in (ctxt',Monad_Source_Context.update fresh environment) end;
    val (updated,environment) = fold store (map_index I heads) (context,entries);
    val cleared = Monad_Source_Context.deleted name environment;
    val result = Variable.bind_term
      (Monad_Source_Context.marker,Monad_Source_Context.encode cleared) updated;
  in Seq.single (Seq.Result (result,state)) end
  handle Match => Seq.empty | TERM _ => Seq.empty | THM _ => Seq.empty);

end;
