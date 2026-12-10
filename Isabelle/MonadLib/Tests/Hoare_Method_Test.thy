theory Hoare_Method_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

lemma state_bind_supplied_rule:
  assumes first: "StateRelHoare.Hoare P c Q"
    and second: "\<And>a. StateRelHoare.Hoare (Q a) (f a) R"
  shows "StateRelHoare.Hoare P (Monad.bind StateRelBasic.state_rel_monad c f) R"
  apply (StateRelHoare.hoare_bind first)
  by (rule second)

lemma error_bind_supplied_rule:
  assumes first: "MonadErrHoare.Hoare P c Q"
    and second: "\<And>a. MonadErrHoare.Hoare (Q a) (f a) R"
  shows "MonadErrHoare.Hoare P (Monad.bind MonadErrBasic.state_rel_monad c f) R"
  apply (MonadErrHoare.hoare_bind first)
  by (rule second)

lemma failed_bind_rule_leaves_the_goal_available:
  assumes first: "StateRelHoare.Hoare P c Q" and wrong: True
    and second: "\<And>a. StateRelHoare.Hoare (Q a) (f a) R"
  shows "StateRelHoare.Hoare P (Monad.bind StateRelBasic.state_rel_monad c f) R"
  apply (fails \<open>StateRelHoare.hoare_bind wrong\<close>)
  apply (StateRelHoare.hoare_bind first)
  by (rule second)

lemma state_conjunction_stops_at_atomic_posts:
  assumes A: "StateRelHoare.Hoare P c A" and B: "StateRelHoare.Hoare P c B"
    and C: "StateRelHoare.Hoare P c C"
  shows "StateRelHoare.Hoare P c (\<lambda>a s. A a s \<and> (B a s \<and> C a s))"
  apply StateRelHoare.hoare_conj
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st orelse Thm.nprems_of st = 3 then all_tac st
    else error "StateRel conjunction must leave three ordered atomic specifications"\<close>)
  apply (rule A)
  apply (rule B)
  by (rule C)

lemma error_conjunction_retains_precondition_obligations:
  assumes A: "MonadErrHoare.Hoare P c A" and B: "MonadErrHoare.Hoare P c B"
  shows "MonadErrHoare.Hoare P c (\<lambda>a s. A a s \<and> B a s)"
  apply MonadErrHoare.hoare_conj
  apply (tactic \<open>fn st =>
    if Method.detect_closure_state st orelse Thm.nprems_of st = 4 then all_tac st
    else error "error conjunction must retain a precondition obligation for each atomic post"\<close>)
  apply assumption
  apply (rule A)
  apply assumption
  by (rule B)

lemma state_conjunction_rejects_atomic_post:
  assumes H: "StateRelHoare.Hoare P c Q"
  shows "StateRelHoare.Hoare P c Q"
  apply (fails \<open>StateRelHoare.hoare_conj\<close>)
  by (rule H)

lemma wrong_monad_intro_fails:
  assumes H: "\<And>x. StateRelHoare.Hoare (P x) c Q"
  shows "StateRelHoare.Hoare (\<lambda>s. \<exists>x. P x s) c Q"
  apply (fails \<open>MonadErrHoare.hoare_intros\<close>)
  apply StateRelHoare.hoare_intros
  by (rule H)

lemma explicit_pre_post_parameters_and_order:
  assumes pre: "\<And>s. P s \<Longrightarrow> P' s"
    and post: "\<And>a s. Q' a s \<Longrightarrow> Q a s"
    and body: "StateRelHoare.Hoare P' c Q'"
  shows "StateRelHoare.Hoare P c Q"
  apply (StateRelHoare.hoare_new_pre_post P' Q')
  apply (rule pre, assumption)
  apply (rule post, assumption)
  by (rule body)

lemma explicit_pre_parameter:
  assumes pre: "\<And>s. P s \<Longrightarrow> P' s" and body: "StateRelHoare.Hoare P' c Q"
  shows "StateRelHoare.Hoare P c Q"
  apply (StateRelHoare.hoare_new_pre P')
  apply (rule pre, assumption)
  by (rule body)

lemma explicit_post_parameter:
  assumes post: "\<And>a s. Q' a s \<Longrightarrow> Q a s" and body: "StateRelHoare.Hoare P c Q'"
  shows "StateRelHoare.Hoare P c Q"
  apply (StateRelHoare.hoare_new_post Q')
  apply (rule post, assumption)
  by (rule body)

lemma state_rec_parameters:
  assumes step: "\<And>W. (\<And>a. StateRelHoare.Hoare (P a) (W a) (Q a)) \<Longrightarrow>
    (\<And>a. StateRelHoare.Hoare (P a) (F W a) (Q a))"
  shows "StateRelHoare.Hoare (P a) (StateRelBasic.function_Rec F a) (Q a)"
  apply (StateRelHoare.hoare_rec P Q)
  by (rule step, assumption)

lemma error_rec_parameters:
  assumes step: "\<And>W. (\<And>a. MonadErrHoare.Hoare (P a) (W a) (Q a)) \<Longrightarrow>
    (\<And>a. MonadErrHoare.Hoare (P a) (F W a) (Q a))"
  shows "MonadErrHoare.Hoare (P a) (MonadErrLoop.function_Rec F a) (Q a)"
  apply (MonadErrHoare.hoare_rec P Q)
  by (rule step, assumption)

lemma rec_entry_rejects_nonrecursive_program:
  assumes H: "StateRelHoare.Hoare (P a) c (Q a)"
  shows "StateRelHoare.Hoare (P a) c (Q a)"
  apply (fails \<open>StateRelHoare.hoare_rec P Q\<close>)
  by (rule H)

lemma state_stateless_intros_repeats_after_introductions:
  assumes H: "B \<Longrightarrow> A \<Longrightarrow> StateRelHoare.Hoare P c Q"
  shows "StateRelHoare.Hoare (\<lambda>s. (P s \<and> A) \<and> B) c Q"
  apply StateRelHoare.stateless_intros
  by (rule H; assumption)

lemma error_stateless_intros_introduces_after_repetition:
  assumes H: "B \<Longrightarrow> MonadErrHoare.Hoare (\<lambda>s. P s \<and> A) c Q"
  shows "MonadErrHoare.Hoare (\<lambda>s. (P s \<and> A) \<and> B) c Q"
  apply MonadErrHoare.stateless_intros
  by (rule H, assumption)

end
