theory Hoare_Extended_Test
  imports MonadLib.StateRelMonad MonadLib.StateRelMonadErr
begin

lemma state_auto_return:
  "StateRelHoare.Hoare P (Monad.ret StateRelBasic.state_rel_monad x) (\<lambda>r s. r=x \<and> P s)"
  by StateRelHoare.hoare_auto

lemma error_step_return:
  "MonadErrHoare.Hoare P (Monad.ret MonadErrBasic.state_rel_monad x) (\<lambda>r s. r=x \<and> P s)"
  by MonadErrHoare.hoare_step

lemma state_auto_unknown_bind_fails:
  assumes H: "StateRelHoare.Hoare P (Monad.bind StateRelBasic.state_rel_monad c f) Q"
  shows "StateRelHoare.Hoare P (Monad.bind StateRelBasic.state_rel_monad c f) Q"
  apply (fails \<open>StateRelHoare.hoare_auto\<close>)
  by (rule H)

lemma error_step_unknown_bind_fails:
  assumes H: "MonadErrHoare.Hoare P (Monad.bind MonadErrBasic.state_rel_monad c f) Q"
  shows "MonadErrHoare.Hoare P (Monad.bind MonadErrBasic.state_rel_monad c f) Q"
  apply (fails \<open>MonadErrHoare.hoare_step\<close>)
  by (rule H)

lemma cross_monad_step_fails:
  "StateRelHoare.Hoare P (Monad.ret StateRelBasic.state_rel_monad x) (\<lambda>r s. r=x \<and> P s)"
  apply (fails \<open>MonadErrHoare.hoare_step\<close>)
  by StateRelHoare.hoare_auto

lemma error_head_case:
  "MonadErrHoare.Hoare P
    (case opt of None \<Rightarrow> Monad.ret MonadErrBasic.state_rel_monad 0
       | Some n \<Rightarrow> Monad.ret MonadErrBasic.state_rel_monad (n::nat))
    (\<lambda>_ s. P s)"
  by MonadErrHoare.hoare_step

lemma state_unit_bind:
  assumes first: "StateRelHoare.Hoare P c (\<lambda>(_::unit) s. Q s)"
    and second: "StateRelHoare.Hoare Q (f ()) R"
  shows "StateRelHoare.Hoare P (Monad.bind StateRelBasic.state_rel_monad c f) R"
  apply (StateRelHoare.hoare_bind' first)
  by (rule second)

lemma error_unit_bind:
  assumes first: "MonadErrHoare.Hoare P c (\<lambda>(_::unit) s. Q s)"
    and second: "MonadErrHoare.Hoare Q (f ()) R"
  shows "MonadErrHoare.Hoare P (Monad.bind MonadErrBasic.state_rel_monad c f) R"
  apply (MonadErrHoare.hoare_bind' first)
  by (rule second)

lemma state_consequence:
  assumes body: "StateRelHoare.Hoare P c Q"
  shows "StateRelHoare.Hoare (\<lambda>s. P s \<and> A s) c (\<lambda>a s. Q a s \<or> B a s)"
  by (StateRelHoare.hoare_cons body)

lemma error_consequence:
  assumes body: "MonadErrHoare.Hoare P c Q"
  shows "MonadErrHoare.Hoare (\<lambda>s. P s \<and> A s) c (\<lambda>a s. Q a s \<or> B a s)"
  by (MonadErrHoare.hoare_cons body)

lemma state_single_failure:
  assumes H: "StateRelHoare.Hoare P c Q"
  shows "StateRelHoare.Hoare P c Q"
  apply (fails \<open>StateRelHoare.hoare_single_s\<close>)
  by (rule H)


lemma consequence_keeps_unrelated_goal:
  assumes body: "StateRelHoare.Hoare P c Q"
  shows "StateRelHoare.Hoare (\<lambda>s. P s \<and> A s) c Q \<and> True"
  apply (rule conjI)
   apply (StateRelHoare.hoare_cons_pre body)
  by (rule TrueI)


lemma state_fix_infers_argument_family:
  fixes a :: int
  assumes step: "\<And>W. (\<And>x. StateRelHoare.Hoare (P x) (W x) (Q x)) \<Longrightarrow>
    (\<And>x. StateRelHoare.Hoare (P x) (F W x) (Q x))"
  shows "StateRelHoare.Hoare (P a) (StateRelBasic.function_Rec F a) (Q a)"
  apply (fails \<open>StateRelHoare.hoare_fix_nolv_auto nat\<close>)
  apply (StateRelHoare.hoare_fix_nolv_auto int)
  apply (rule step)
  by assumption

lemma error_fix_infers_argument_family:
  fixes a :: int
  assumes step: "\<And>W. (\<And>x. MonadErrHoare.Hoare (P x) (W x) (Q x)) \<Longrightarrow>
    (\<And>x. MonadErrHoare.Hoare (P x) (F W x) (Q x))"
  shows "MonadErrHoare.Hoare (P a) (MonadErrLoop.function_Rec F a) (Q a)"
  apply (MonadErrHoare.hoare_rec_nolv_auto int)
  apply (rule step)
  by assumption

lemma state_fix_infers_local_value:
  fixes a :: int and c :: bool
  assumes step: "\<And>W. (\<And>x v. StateRelHoare.Hoare (P x v) (W x) (Q x v)) \<Longrightarrow>
    (\<And>x v. StateRelHoare.Hoare (P x v) (F W x) (Q x v))"
  shows "StateRelHoare.Hoare (P a c) (StateRelBasic.function_Rec F a) (Q a c)"
  apply (StateRelHoare.hoare_fix_lv_auto int bool c)
  apply (rule step)
  by assumption

lemma error_fix_infers_local_value:
  fixes a :: int and c :: bool
  assumes step: "\<And>W. (\<And>x v. MonadErrHoare.Hoare (P x v) (W x) (Q x v)) \<Longrightarrow>
    (\<And>x v. MonadErrHoare.Hoare (P x v) (F W x) (Q x v))"
  shows "MonadErrHoare.Hoare (P a c) (MonadErrLoop.function_Rec F a) (Q a c)"
  apply (MonadErrHoare.hoare_rec_lv_auto int bool c)
  apply (rule step)
  by assumption


ML \<open>
  val ctxt = @{context};
  val conjunction = @{prop "(A::bool) \<and> B"};
  val original = Goal.init (Thm.cterm_of ctxt conjunction);
  val result = Seq.hd (Monad_Methods.source_auto_tac ctxt 1 original);
  val _ = if Thm.prop_of original aconv Thm.prop_of result then ()
    else error "Source auto partially split an unsolved conjunction";
\<close>

end
