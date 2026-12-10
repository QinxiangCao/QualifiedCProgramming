theory Safe_Context_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

lemma state_guard_contexts:
  fixes Q :: "nat \<Rightarrow> bool"
  assumes base: "Q 0" and advance: "\<And>n. Q n \<Longrightarrow> Q (Suc n)"
    and H: "safeexec_lib.safeExec P
      (Monad.bind StateRelBasic.state_rel_monad (StateRelBasic.test' (\<forall>n. Q n)) (\<lambda>_. c)) X"
  shows True
proof (safeexec_lib.safe_step H)
  case step
  have updated: "safeexec_lib.safeExec P c X" by (rule step.H)
  have view: "safeexec_lib.safeExec P c X"
    apply (fails \<open>safeexec_lib.safe_step H\<close>)
    by (rule updated)
  show ?case by simp
next
  case condition1
  have original: "safeexec_lib.safeExec P
      (Monad.bind StateRelBasic.state_rel_monad (StateRelBasic.test' (\<forall>n. Q n)) (\<lambda>_. c)) X"
    by (rule condition1.H)
  show ?case
  proof (intro allI)
    fix n
    show "Q n" by (induction n) (use base advance in auto)
  qed
qed

lemma error_assert_context:
  assumes H: "monadesafe_lib.safeExec P
    (Monad.bind MonadErrBasic.state_rel_monad (MonadErrBasic.assert B) (\<lambda>_. c)) X"
  shows "B \<and> monadesafe_lib.safeExec P c X"
proof (monadesafe_lib.safe_step H)
  case step
  show ?case using step.Hcondition step.H by blast
qed

lemma state_choice_context:
  assumes H: "safeexec_lib.safeExec P (StateRelBasic.choice c d) X"
  shows "safeexec_lib.safeExec P c X"
proof (safeexec_lib.safe_choice_l H)
  case step
  show ?case by (rule step.H)
qed

lemma error_choice_context:
  assumes H: "monadesafe_lib.safeExec P (MonadErrBasic.choice c d) X"
  shows "monadesafe_lib.safeExec P d X"
proof (monadesafe_lib.safe_choice_r H)
  case step
  show ?case by (rule step.H)
qed

lemma unsupported_selected_fact_fails:
  assumes H: "safeexec_lib.safeExec P c X"
  shows "safeexec_lib.safeExec P c X"
  apply (fails \<open>safeexec_lib.safe_step H\<close>)
  by (rule H)

lemma wrong_monad_fact_fails:
  assumes H: "safeexec_lib.safeExec P (StateRelBasic.choice c d) X"
  shows "safeexec_lib.safeExec P (StateRelBasic.choice c d) X"
  apply (fails \<open>monadesafe_lib.safe_choice_l H\<close>)
  by (rule H)

lemma state_one_abstract_step:
  assumes H: "safeexec_lib.safeExec P (Monad.bind StateRelBasic.state_rel_monad c f) X"
    and run: "safeexec_lib.hs_eval c P Q a"
  shows "safeexec_lib.safeExec Q (f a) X"
proof (safeexec_lib.prove_by_one_abs_step a)
  case step
  ML_val \<open>if can (Monad_Source_Context.selected @{context}) "H"
    then error "Consumed source hypothesis remains active" else ()\<close>
  show ?case by (rule run)
qed
lemma error_one_abstract_step:
  assumes H: "monadesafe_lib.safeExec P (Monad.bind MonadErrBasic.state_rel_monad c f) X"
    and run: "monadesafe_lib.hs_eval c P Q a"
  shows "monadesafe_lib.safeExec Q (f a) X"
proof (monadesafe_lib.prove_by_one_abs_step a)
  case step
  show ?case by (rule run)
qed

lemma nested_guard_order:
  fixes Q R :: "nat \<Rightarrow> bool"
  assumes q0: "Q 0" and qs: "\<And>n. Q n \<Longrightarrow> Q (Suc n)"
    and r0: "R 0" and rs: "\<And>n. R n \<Longrightarrow> R (Suc n)"
    and H: "safeexec_lib.safeExec P
      (Monad.bind StateRelBasic.state_rel_monad (StateRelBasic.test' (\<forall>n. Q n)) (\<lambda>_.
        Monad.bind StateRelBasic.state_rel_monad (StateRelBasic.test' (\<forall>n. R n)) (\<lambda>_. c))) X"
  shows True
proof (safeexec_lib.safe_step H)
  case step
  have final: "safeexec_lib.safeExec P c X" by (rule step.H)
  show ?case by simp
next
  case condition1
  have middle: "safeexec_lib.safeExec P
    (Monad.bind StateRelBasic.state_rel_monad (StateRelBasic.test' (\<forall>n. R n)) (\<lambda>_. c)) X"
    by (rule condition1.H)
  show ?case
  proof (intro allI)
    fix n
    show "R n" by (induction n) (use r0 rs in auto)
  qed
next
  case condition2
  have original: "safeexec_lib.safeExec P
      (Monad.bind StateRelBasic.state_rel_monad (StateRelBasic.test' (\<forall>n. Q n)) (\<lambda>_.
        Monad.bind StateRelBasic.state_rel_monad (StateRelBasic.test' (\<forall>n. R n)) (\<lambda>_. c))) X"
    by (rule condition2.H)
  show ?case
  proof (intro allI)
    fix n
    show "Q n" by (induction n) (use q0 qs in auto)
  qed
qed

end
