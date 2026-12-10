theory Method_Bundle_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

ML \<open>
  fun check_unselected ctxt =
    let val goal = Goal.init (Thm.cterm_of ctxt @{prop "True"});
        val method = Method.method_cmd ctxt (Token.make_src ("monad_law", Position.none) []) ctxt;
    in if is_some (Seq.pull (NO_CONTEXT_TACTIC ctxt (method []) goal))
       then error "A short MonadLib method ran without an explicit bundle" else () end;
  val _ = check_unselected @{context};
\<close>

context includes StateRelMonad.method_names
begin
lemma selected_state_method:
  "Monad.bind StateRelBasic.state_rel_monad (Monad.ret StateRelBasic.state_rel_monad x) f = f x"
  apply monad_law
  by (rule refl)
lemma selected_state_parameter_parser:
  assumes first: "StateRelHoare.Hoare P c Q"
    and second: "\<And>a. StateRelHoare.Hoare (Q a) (f a) R"
  shows "StateRelHoare.Hoare P (Monad.bind StateRelBasic.state_rel_monad c f) R"
  apply (hoare_bind first)
  by (rule second)
end

context includes StateRelMonadErr.method_names
begin
lemma selected_error_method:
  "Monad.bind MonadErrBasic.state_rel_monad (Monad.ret MonadErrBasic.state_rel_monad x) f = f x"
  apply monad_law
  by (rule refl)
lemma selected_error_parameter_parser:
  assumes first: "MonadErrHoare.Hoare P c Q"
    and second: "\<And>a. MonadErrHoare.Hoare (Q a) (f a) R"
  shows "MonadErrHoare.Hoare P (Monad.bind MonadErrBasic.state_rel_monad c f) R"
  apply (hoare_bind first)
  by (rule second)
end

ML \<open>check_unselected @{context}\<close>

end
