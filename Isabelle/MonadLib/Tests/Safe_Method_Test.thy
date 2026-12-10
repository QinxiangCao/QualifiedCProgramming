theory Safe_Method_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

context includes StateRelBasic.monad_syntax
begin

lemma state_choice_normalizes_first:
  assumes H: "safeexec_lib.hs_eval c P Q a"
  shows "safeexec_lib.hs_eval (x <- return ();; StateRelBasic.choice c d) P Q a"
  apply safeexec_lib.abs_choice_left
  by (rule H)

lemma state_choice_right:
  assumes H: "safeexec_lib.hs_eval d P Q a"
  shows "safeexec_lib.hs_eval (StateRelBasic.choice c d) P Q a"
  apply safeexec_lib.abs_choice_right
  by (rule H)

lemma state_return_step:
  "safeexec_lib.hs_eval (return a) P P a"
  by safeexec_lib.abs_ret_step

lemma state_test_step_orders_obligations:
  assumes condition: B and continuation: "safeexec_lib.hs_eval c P Q a"
  shows "safeexec_lib.hs_eval (StateRelBasic.test' B;; c) P Q a"
  apply safeexec_lib.abs_test_step
  apply (rule condition)
  by (rule continuation)

end

context includes MonadErrBasic.monad_syntax
begin

lemma error_choice_does_not_normalize_first:
  assumes H: "monadesafe_lib.hs_eval c P Q a"
  shows "monadesafe_lib.hs_eval (x <- return ();; MonadErrBasic.choice c d) P Q a"
  apply (fails \<open>monadesafe_lib.abs_choice_left\<close>)
  apply MonadErrBasic.prog_nf
  apply monadesafe_lib.abs_choice_left
  by (rule H)

lemma error_choice_right:
  assumes H: "monadesafe_lib.hs_eval d P Q a"
  shows "monadesafe_lib.hs_eval (MonadErrBasic.choice c d) P Q a"
  apply monadesafe_lib.abs_choice_right
  by (rule H)

lemma error_return_step:
  "monadesafe_lib.hs_eval (return a) P P a"
  by monadesafe_lib.abs_ret_step

lemma error_test_step_orders_obligations:
  assumes condition: B and continuation: "monadesafe_lib.hs_eval c P Q a"
  shows "monadesafe_lib.hs_eval (MonadErrBasic.testPure B;; c) P Q a"
  apply monadesafe_lib.abs_test_step
  apply (rule condition)
  by (rule continuation)

lemma error_assert_step_source_carriers:
  assumes condition: B and continuation: "monadesafe_lib.hs_eval c MonadErrBasic.ATrue MonadErrBasic.ATrue a"
  shows "monadesafe_lib.hs_eval (MonadErrBasic.assert B;; c) MonadErrBasic.ATrue MonadErrBasic.ATrue a"
  apply monadesafe_lib.abs_assert_step
  apply (rule condition)
  by (rule continuation)

lemma error_assert_step_does_not_generalize_source_rule:
  assumes H: "monadesafe_lib.hs_eval (MonadErrBasic.assert B;; c) P Q a"
  shows "monadesafe_lib.hs_eval (MonadErrBasic.assert B;; c) P Q a"
  apply (fails \<open>monadesafe_lib.abs_assert_step\<close>)
  by (rule H)

end

lemma splits_preserves_atomic_goals:
  assumes A B C
  shows "A \<and> (B \<and> C)"
  apply safeexec_lib.splits
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st orelse Thm.nprems_of st = 3 then all_tac st
    else error "splits must leave atomic goals open"\<close>)
  apply (rule assms(1))
  apply (rule assms(2))
  by (rule assms(3))

lemma error_splits_noop:
  assumes P
  shows P
  apply monadesafe_lib.splits
  by (rule assms)

lemma raw_error_test_step:
  assumes condition: B and continuation: "monadesafe_lib.hs_eval c P Q a"
  shows "monadesafe_lib.hs_eval (MonadErr.bind (MonadErrBasic.testPure B) (\<lambda>_. c)) P Q a"
  apply monadesafe_lib.abs_test_step
  apply (rule condition)
  by (rule continuation)

lemma raw_state_test_step:
  assumes condition: B and continuation: "safeexec_lib.hs_eval c P Q a"
  shows "safeexec_lib.hs_eval (StateRelMonad.bind (StateRelBasic.test' B) (\<lambda>_. c)) P Q a"
  apply (fails \<open>safeexec_lib.abs_test_step\<close>)
  apply (subst StateRelBasic.dictionary_bind_evaluation[symmetric])
  apply safeexec_lib.abs_test_step
  apply (rule condition)
  by (rule continuation)

end
