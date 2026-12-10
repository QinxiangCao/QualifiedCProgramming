structure QCP_CompCert_Inv =
struct
  fun predicate_cases_tac ctxt facts =
    (case facts of
      [fact] =>
        if null (Induct.find_casesP ctxt (Thm.concl_of fact)) then K no_tac
        else Induct.cases_tac ctxt true [] NONE [fact]
    | _ => K no_tac);

  fun conjunction_tac ctxt facts =
    (case facts of
      [fact] =>
        (case try HOLogic.dest_Trueprop (Thm.concl_of fact) of
          SOME (Const (name, _) $ _ $ _) =>
            if name = @{const_name HOL.conj}
            then Method.insert_tac ctxt [fact] THEN' eresolve_tac ctxt [@{thm conjE}]
            else K no_tac
        | _ => K no_tac)
    | _ => K no_tac);

  fun simplified_fact_tac ctxt facts =
    (case facts of
      [fact] =>
        let val simplified = Simplifier.full_simplify ctxt fact
        in
          if Thm.prop_of simplified aconv Thm.prop_of fact then K no_tac
          else Method.insert_tac ctxt [simplified]
        end
    | _ => K no_tac);
end;
