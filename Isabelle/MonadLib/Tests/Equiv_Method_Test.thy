theory Equiv_Method_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

ML \<open>
  fun run_source_method name prop =
    let val ctxt = @{context};
        val start = Goal.init (Thm.cterm_of ctxt prop);
        val method = Method.method_cmd ctxt (Token.make_src (name, Position.none) []) ctxt;
    in (case Seq.pull (NO_CONTEXT_TACTIC ctxt (method []) start) of
         SOME (result, _) => result | NONE => error (name ^ " unexpectedly failed")) end;
  val state_goal = @{prop "Monad.bind StateRelBasic.state_rel_monad
    (c::(nat,bool) StateRelMonad.M) (f::bool \<Rightarrow> (nat,int) StateRelMonad.M) =
    Monad.bind StateRelBasic.state_rel_monad (d::(nat,bool) StateRelMonad.M) (g::bool \<Rightarrow> (nat,int) StateRelMonad.M)"};
  val state_result = run_source_method @{method StateRelHoare.monad_equiv} state_goal;
  val state_expected = [@{prop "\<And>s::nat. (c::(nat,bool) StateRelMonad.M) s=d s"},
    @{prop "\<And>a::bool. (f::bool \<Rightarrow> (nat,int) StateRelMonad.M) a=g a"}];
  val _ = if eq_list (op aconv) (Thm.prems_of state_result, state_expected) then ()
    else error ("StateRel equivalence residuals: " ^ Syntax.string_of_term @{context} (Thm.prop_of state_result));
  val error_goal = @{prop "MonadErrBasic.ProgramPO.equiv
    (Monad.bind MonadErrBasic.state_rel_monad (c::(nat,bool) MonadErr.M)
      (f::bool \<Rightarrow> (nat,int) MonadErr.M))
    (Monad.bind MonadErrBasic.state_rel_monad (d::(nat,bool) MonadErr.M) (g::bool \<Rightarrow> (nat,int) MonadErr.M))"};
  val error_result = run_source_method @{method MonadErrHoare.monad_equiv} error_goal;
  val error_expected = [@{prop "MonadErrBasic.ProgramPO.equiv (c::(nat,bool) MonadErr.M) d"},
    @{prop "PartialOrder_Setoid.Equiv.equiv (MonadErrLoop.function_equiv MonadErrBasic.program_equiv)
      (f::bool \<Rightarrow> (nat,int) MonadErr.M) g"}];
  val _ = if eq_list (op aconv) (Thm.prems_of error_result, error_expected) then ()
    else error ("MonadErr equivalence residuals: " ^ Syntax.string_of_term @{context} (Thm.prop_of error_result));
\<close>

lemma state_apply_equivalent_program:
  assumes H: "StateRelHoare.Hoare P c Q"
  shows "StateRelHoare.Hoare P
    (Monad.bind StateRelBasic.state_rel_monad (Monad.ret StateRelBasic.state_rel_monad ()) (\<lambda>_. c)) Q"
  by (StateRelHoare.hoare_apply H)

lemma error_apply_equivalent_program:
  assumes H: "MonadErrHoare.Hoare P c Q"
  shows "MonadErrHoare.Hoare P
    (Monad.bind MonadErrBasic.state_rel_monad (Monad.ret MonadErrBasic.state_rel_monad ()) (\<lambda>_. c)) Q"
  by (MonadErrHoare.hoare_apply H)

end
