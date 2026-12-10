structure Monad_Safe_Methods =
struct
open Monad_Source_Context;
datatype operation = Guard of thm | Assert of thm | Choose of thm;
type prepared = {schema: thm, next: term, assertion: term option, guarded: bool};
fun specialize ctxt rule major prop =
  Thm.instantiate (Thm.match (Thm.cprem_of rule major, Thm.cterm_of ctxt prop)) rule;
fun feed rule fact =
  Thm.implies_elim (Thm.instantiate (Thm.match (Thm.cprem_of rule 1, Thm.cprop_of fact)) rule) fact;
fun prepare ctxt (Guard rule) prop =
      let val transfer = specialize ctxt rule 2 prop
      in {schema = feed @{thm source_guard_case} transfer, next = Thm.concl_of transfer,
          assertion = NONE, guarded = true}: prepared end
  | prepare ctxt (Assert rule) prop =
      let val transfer = specialize ctxt rule 1 prop;
          val (condition, next) = HOLogic.dest_bin @{const_name HOL.conj} HOLogic.boolT (HOLogic.dest_Trueprop (Thm.concl_of transfer))
      in {schema = feed @{thm source_assert_case} transfer, next = HOLogic.mk_Trueprop next,
          assertion = SOME (HOLogic.mk_Trueprop condition), guarded = false}: prepared end
  | prepare ctxt (Choose rule) prop =
      let val transfer = specialize ctxt rule 1 prop
      in {schema = feed @{thm source_fact_case} transfer, next = Thm.concl_of transfer,
          assertion = NONE, guarded = false}: prepared end;
fun first_prepared ctxt operations prop =
  get_first (fn operation => try (prepare ctxt operation) prop) operations;
fun nth_prem_conv 1 conversion = Conv.implies_conv conversion Conv.all_conv
  | nth_prem_conv n conversion = Conv.implies_conv Conv.all_conv (nth_prem_conv (n-1) conversion);
fun property ctxt ({reference = Pending prop, ...}: entry) = prop
  | property ctxt entry = Thm.prop_of (fact_of ctxt entry);
fun goal_selected ctxt name env goal =
  let val expected = property ctxt (the (find name env));
      val indexed = map_index (fn (i, hyp) => (i+1, hyp)) (Logic.strip_assums_hyp goal)
  in the (find_first (fn (_, hyp) => Pattern.matches (Proof_Context.theory_of ctxt) (expected, hyp)) (rev indexed)) end;
fun replace_head replacement frames = replacement @ tl frames;
fun next_frames name prior ({next, assertion, guarded, ...}: prepared) =
  let val main = (case assertion of NONE => pending name next prior
                   | SOME condition => Monad_Source_Context.assertion name condition next prior)
  in if guarded then [main, prior] else [main] end;
fun case_method rules operations initial name ctxt = Method.CONTEXT_METHOD (fn _ => fn (context, original) =>
  let
    val (selected_entry, selected_fact, base) = selected context name;
    val logical_name = name_of selected_entry;
    val normalized = Local_Defs.unfold context rules selected_fact;
    val prior = pending logical_name (Thm.prop_of normalized) base;
    val prepared = the (first_prepared context initial (Thm.prop_of normalized));
    val frames = Unsynchronized.ref [prior];
    fun freeze local_ctxt term = hd (Variable.export_terms local_ctxt context [term]);
    fun normalize index = Subgoal.FOCUS_PARAMS (fn {context = local_ctxt, concl, ...} => fn st =>
      let val (number, _) = goal_selected local_ctxt logical_name (hd (!frames)) (Thm.term_of concl);
          val conv = nth_prem_conv number
            (Raw_Simplifier.rewrite local_ctxt false (Monad_Methods.meta_rules local_ctxt rules));
          val result = Conv.gconv_rule conv 1 st;
          val prop = Logic.nth_prem (number, Thm.term_of (Thm.cprem_of result 1));
          val updated = pending logical_name (freeze local_ctxt prop) (hd (!frames));
          val _ = frames := updated :: tl (!frames)
      in Seq.single result end) context index;
    fun optional_step index st =
      let val saved = !frames
      in case Seq.pull (step index st) of
           NONE => (frames := saved; Seq.single st)
         | SOME (result, _) => Seq.single result
      end
    and continuation index = normalize index THEN optional_step index
    and step index = Subgoal.FOCUS_PARAMS (fn {context = local_ctxt, concl, ...} => fn st =>
      let
        val (number, prop) = goal_selected local_ctxt logical_name (hd (!frames)) (Thm.term_of concl);
        val raw = the (first_prepared local_ctxt operations prop);
        val prepared = {schema = #schema raw, next = freeze local_ctxt (#next raw),
          assertion = Option.map (freeze local_ctxt) (#assertion raw), guarded = #guarded raw}: prepared;
        val result = Seq.hd ((rotate_tac (number-1) 1 THEN eresolve_tac local_ctxt [#schema prepared] 1) st);
        val _ = frames := replace_head (next_frames logical_name (hd (!frames)) prepared) (!frames)
      in finish (#guarded prepared) result end
      handle Option.Option => Seq.empty | Match => Seq.empty) context index
    and finish guarded st =
      let val outside = length (!frames) - (if guarded then 2 else 1);
          val result = Seq.hd (continuation 1 st)
      in if not guarded then Seq.single result else
        let val index = Thm.nprems_of result;
            val frame_index = length (!frames) - outside - 1;
            val env = nth (!frames) frame_index;
            val clean = Proof_Context.init_global (Proof_Context.theory_of context)
              |> Variable.declare_term (Thm.prop_of result);
            val existing = map_filter (try (fact_of context)) env;
            val proved = Seq.hd (SELECT_GOAL
              (TRY (Monad_Methods.solved (Method.insert_tac clean existing 1 THEN auto_tac clean))) index result);
            val _ = if Thm.nprems_of proved < Thm.nprems_of result
              then frames := take frame_index (!frames) @ drop (frame_index+1) (!frames) else ()
        in Seq.single proved end
      end;
    fun run st =
      let val result = Seq.hd (resolve_tac context [#schema prepared OF [normalized]] 1 st);
          val _ = frames := next_frames logical_name prior prepared
      in finish (#guarded prepared) result end;
    val result = Seq.hd (SELECT_GOAL run 1 original);
    val case_info = Monad_Source_Context.cases context (!frames) result;
    val updated = Proof_Context.update_cases case_info context
  in Seq.single (Seq.Result (updated, result)) end
  handle Option.Option => Seq.empty | Match => Seq.empty | THM _ => Seq.empty | TERM _ => Seq.empty);

fun one_abs_step safe_name rule value ctxt = Method.CONTEXT_METHOD (fn _ => fn (context, original) =>
  let
    val env = environment context;
    fun candidate (name, fact) =
      let
        val (head, args) = strip_comb (HOLogic.dest_Trueprop (Thm.prop_of fact));
        val _ = if fst (dest_Const head) = safe_name andalso length args = 3 then () else raise Match;
        val instantiated = Drule.infer_instantiate context [( ("a", 0), Thm.cterm_of context value)] rule;
        val applicable = Drule.rotate_prems 1 instantiated OF [fact];
        val result = Seq.hd (SELECT_GOAL (resolve_tac context [applicable] 1) 1 original);
        val updated_env = deleted name env;
        val info = Monad_Source_Context.cases context [updated_env] result;
      in SOME (Proof_Context.update_cases info context, result) end
      handle Match => NONE | Option.Option => NONE | THM _ => NONE | TERM _ => NONE | TYPE _ => NONE;
  in case get_first candidate (active_facts context) of
       NONE => Seq.empty
     | SOME result => Seq.single (Seq.Result result)
  end);

end;
