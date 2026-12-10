structure QCP_SimpleC_Term_Rewrite =
struct
  fun rewrite_with ctxt theorem_names term =
    let
      val rules = maps (Proof_Context.get_thms ctxt) theorem_names;
      val simps = put_simpset HOL_basic_ss ctxt addsimps rules;
      val result =
        term
        |> Thm.cterm_of ctxt
        |> Simplifier.rewrite simps
        |> Thm.rhs_of
        |> Thm.term_of;
    in result end;

  fun changed label transform value =
    let val result = transform value
    in
      if result aconv value
      then raise TERM (label ^ ": no registered source form occurs", [value])
      else result
    end;

  fun head (term $ _) = head term
    | head term = term;

  fun nonempty label values =
    if null values then error (label ^ ": the source tactic rejects an empty list")
    else values;

  fun replace_unfolded_hypothesis theorem_names ctxt facts =
    (case facts of
      [fact] =>
        let
          val rules = maps (Proof_Context.get_thms ctxt) theorem_names;
          val simps = put_simpset HOL_basic_ss ctxt addsimps rules;
          val simplified = Simplifier.full_simplify simps fact;
        in
          if Thm.prop_of simplified aconv Thm.prop_of fact
          then K no_tac
          else Method.insert_tac ctxt [simplified]
        end
    | [] => K no_tac
    | _ => K no_tac);
end;
