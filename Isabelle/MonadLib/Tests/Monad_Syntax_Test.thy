theory Monad_Syntax_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

context includes StateRelBasic.monad_syntax
begin

lemma state_tuple_binding:
  "((x,y) <- return (True, 3::nat);; return (if x then y else 0)) =
    (StateRelMonad.ret 3 :: int \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> bool)"
  by (simp add: StateRelBasic.state_rel_monad_def StateRelBasic.bind_ret_left)

lemma state_sequence:
  "(return ();; return True) =
    (StateRelMonad.ret True :: int \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> bool)"
  by (simp add: StateRelBasic.state_rel_monad_def StateRelBasic.bind_ret_left)

lemma state_source_syntax_normalizes:
  fixes c :: "int \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> bool"
  shows "(x <- return (0::nat);; c) = c"
  apply StateRelHoare.monad_law
  by (rule refl)

lemma state_selected_fact_normalizes:
  fixes c :: "int \<Rightarrow> bool \<Rightarrow> int \<Rightarrow> bool"
  assumes H: "(x <- return (0::nat);; c) = c" and J: P
  shows P
  apply (StateRelBasic.prog_nf in H)
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.prop_of (Proof_Context.get_thm @{context} "H") aconv @{prop "c = c"}
    then all_tac st else error "StateRel prog_nf did not rewrite the selected fact"\<close>)
  by (rule J)

end

context includes MonadErrBasic.monad_syntax
begin

lemma error_tuple_binding:
  "((x,y) <- return (True, 3::nat);; return (if x then y else 0)) =
    (MonadErr.ret 3 :: (int,nat) MonadErr.M)"
  by (simp add: MonadErrBasic.state_rel_monad_def
      MonadErrBasic.bind_ret_l[unfolded MonadErrBasic.program_equiv_is_record_equality])

lemma error_sequence:
  "(return ();; return True) = (MonadErr.ret True :: (int,bool) MonadErr.M)"
  by (simp add: MonadErrBasic.state_rel_monad_def
      MonadErrBasic.bind_ret_l[unfolded MonadErrBasic.program_equiv_is_record_equality])

lemma error_source_syntax_normalizes:
  fixes c :: "(int,bool) MonadErr.M"
  shows "(x <- c;; return x) = c"
  apply MonadErrHoare.monad_law
  by (rule refl)

lemma error_selected_fact_normalizes:
  fixes c :: "(int,bool) MonadErr.M"
  assumes H: "(x <- return (0::nat);; c) = c" and J: P
  shows P
  apply (MonadErrBasic.prog_nf in H)
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st then all_tac st
    else if Thm.prop_of (Proof_Context.get_thm @{context} "H") aconv @{prop "c = c"}
    then all_tac st else error "error prog_nf did not rewrite the selected fact"\<close>)
  by (rule J)

end

end
