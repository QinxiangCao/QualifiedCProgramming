theory safeexec_lib
  imports "./StateRelBasic" "./StateRelHoare" "../Support/Monad_Method_Logic"
begin

unbundle proper_relation_syntax


definition safe :: "'s \<Rightarrow> ('s,'a) program \<Rightarrow> ('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> bool" where
  "safe s c X \<longleftrightarrow> weakestpre c X s"

definition safeExec :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,'a) program \<Rightarrow> ('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> bool" where
  "safeExec P c X \<longleftrightarrow> (\<exists>s. P s \<and> safe s c X)"

definition result_state :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,'a) program \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool" where
  "result_state P c = (\<lambda>a t. \<exists>s. P s \<and> c s a t)"

definition hs_eval :: "('s,'a) program \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool" where
  "hs_eval c P P' a \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>t. c s a t \<and> P' t))"

method splits = ((intro conjI)?)

type_synonym 's asrt = "'s \<Rightarrow> bool"

lemma hs_eval_equiv_angelic_triple:
  fixes c1 P a Q
  shows "hs_eval c1 P Q a \<longleftrightarrow> valid_angelic_triple P c1 (\<lambda>r s. r=a \<and> Q s)"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def valid_angelic_triple_def; blast)

lemma highstepbind_derive:
  fixes c1 c2 P a P' X
  shows "hs_eval c1 P P' a \<Longrightarrow> safeExec P (StateRelMonad.bind c1 c2) X \<Longrightarrow> safeExec P' (c2 a) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.bind_def; blast)

lemma highstepseq_derive:
  fixes c1 c2 P P' X
  shows "(\<exists>a. hs_eval c1 P P' a) \<Longrightarrow> safeExec P (StateRelMonad.bind c1 (\<lambda>_. c2)) X \<Longrightarrow> safeExec P' c2 X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.bind_def; blast)

lemma hseval_stateless_ret:
  fixes m a
  shows "m () a () \<Longrightarrow> hs_eval m ATrue ATrue a"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def ATrue_def; blast)

lemma ret_eq:
  fixes s s0 a a0
  shows "StateRelMonad.ret a s a0 s0 \<longleftrightarrow> s=s0 \<and> a0=a"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.ret_def; blast)

lemma highstependret_derive:
  fixes c1 P a P' X
  shows "hs_eval c1 P (P' a) a \<Longrightarrow> safeExec P c1 X \<Longrightarrow> safeExec (P' a) (StateRelMonad.ret a) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.ret_def; blast)

lemma highstepend_derive:
  fixes c1 P P' X
  shows "(\<exists>a. hs_eval c1 P P' a) \<Longrightarrow> safeExec P (c1::('s,unit) program) X \<Longrightarrow> safeExec P' (StateRelMonad.ret ()) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.ret_def; blast)

lemma highret_eval1:
  fixes P a
  shows "\<exists>r. hs_eval (StateRelMonad.ret a) P P r"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.ret_def; blast)

lemma highret_eval2:
  fixes P a
  shows "hs_eval (StateRelMonad.ret a) P P a"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.ret_def; blast)

lemma hsevalbind_derive:
  fixes c1 c2 P P' a Q b
  shows "hs_eval c1 P (P' a) a \<Longrightarrow> hs_eval (c2 a) (P' a) (Q b) b \<Longrightarrow> hs_eval (StateRelMonad.bind c1 c2) P (Q b) b"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.bind_def; blast)

lemma hsevalbind_derive':
  fixes c1 c2 P P' a Q b
  shows "hs_eval c1 P P' a \<Longrightarrow> hs_eval (c2 a) P' Q b \<Longrightarrow> hs_eval (StateRelMonad.bind c1 c2) P Q b"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.bind_def; blast)

lemma hsevalchoice_left_derive:
  fixes c1 c2 P Q a
  shows "hs_eval c1 P Q a \<Longrightarrow> hs_eval (choice c1 c2) P Q a"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def choice_def; blast)

lemma hsevalchoice_right_derive:
  fixes c1 c2 P Q a
  shows "hs_eval c2 P Q a \<Longrightarrow> hs_eval (choice c1 c2) P Q a"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def choice_def; blast)

lemma hsevaltest_derive:
  fixes P Q a
  shows "Q \<Longrightarrow> hs_eval (test' Q) P P a"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def test'_def; blast)

lemma hs_eval_proequiv:
  fixes c1 c2 P Q a
  shows "c1=c2 \<Longrightarrow> hs_eval c1 P Q a \<Longrightarrow> hs_eval c2 P Q a"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def ; blast)

lemma safeExec_ex:
  fixes P c X
  shows "(\<exists>a. safeExec (P a) c X) \<longleftrightarrow> safeExec (\<lambda>s. \<exists>a. P a s) c X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def ; blast)

lemma safeExec_prorefine:
  fixes c1 c2 P X
  shows "c2 \<le> c1 \<Longrightarrow> safeExec P c1 X \<Longrightarrow> safeExec P c2 X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def le_fun_def le_bool_def; blast)

lemma safeExec_X_subset:
  fixes c P X1 X2
  shows "X1 \<le> X2 \<Longrightarrow> safeExec P c X1 \<Longrightarrow> safeExec P c X2"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def le_fun_def le_bool_def; blast)

lemma safeExec_proequiv:
  fixes c1 c2 P X
  shows "c1=c2 \<Longrightarrow> safeExec P c1 X \<Longrightarrow> safeExec P c2 X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def ; blast)

lemma safeExec_choice_l:
  fixes c1 c2 P X
  shows "safeExec P (choice c1 c2) X \<Longrightarrow> safeExec P c1 X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def choice_def; blast)

lemma safeExec_choice_r:
  fixes c1 c2 P X
  shows "safeExec P (choice c1 c2) X \<Longrightarrow> safeExec P c2 X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def choice_def; blast)

lemma safeExec_test':
  fixes Q P X
  shows "Q \<Longrightarrow> safeExec P (test' Q) X \<Longrightarrow> safeExec P (StateRelMonad.ret ()) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def test'_def StateRelMonad.ret_def; blast)

lemma safeExec_testst:
  fixes Q P X
  shows "(\<And>s. P s \<Longrightarrow> Q s) \<Longrightarrow> safeExec P (test Q) X \<Longrightarrow> safeExec P (StateRelMonad.ret ()) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def test_def StateRelMonad.ret_def; blast)

lemma safeExec_any:
  fixes Q P X q
  shows "safeExec P (any Q) X \<Longrightarrow> safeExec P (StateRelMonad.ret q) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def any_def StateRelMonad.ret_def; blast)

lemma safeExec_get:
  fixes Pa P X a
  shows "(\<And>s. P s \<Longrightarrow> Pa s a) \<Longrightarrow> safeExec P (get Pa) X \<Longrightarrow> safeExec P (StateRelMonad.ret a) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def get_def StateRelMonad.ret_def; blast)

lemma safeExec_get':
  fixes f P X a
  shows "(\<And>s. P s \<Longrightarrow> a=f s) \<Longrightarrow> safeExec P (get' f) X \<Longrightarrow> safeExec P (StateRelMonad.ret a) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def get'_def get_def StateRelMonad.ret_def; blast)

lemma safeExec_update':
  fixes f P X
  shows "safeExec P (update' f) X \<Longrightarrow> safeExec (\<lambda>s. \<exists>s0. s=f s0 \<and> P s0) (StateRelMonad.ret ()) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def update'_def update_def StateRelMonad.ret_def; blast)

lemma safeExec_update:
  fixes R P X
  shows "(\<And>s. P s \<Longrightarrow> \<exists>t. R s t) \<Longrightarrow> safeExec P (update R) X \<Longrightarrow> safeExec (\<lambda>s. \<exists>s0. R s0 s \<and> P s0) (StateRelMonad.ret ()) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def update_def StateRelMonad.ret_def; blast)

lemma safeExec_bind_reta:
  fixes c1 c2 P P' a
  assumes H: "\<And>X. safeExec P c1 X \<Longrightarrow> safeExec P' (StateRelMonad.ret a) X"
    and pre: "safeExec P (StateRelMonad.bind c1 c2) X"
  shows "safeExec P' (c2 a) X"
  using H[of "\<lambda>a. weakestpre (c2 a) X"] pre
  by (simp add: safeExec_def safe_def wp_bind wp_ret)

lemma safeExec_bind_reta_target:
  fixes c1 c2 P P' a c
  assumes H: "\<And>X. safeExec P c1 X \<Longrightarrow> safeExec P' (StateRelMonad.ret a) X"
    and pre: "safeExec P (StateRelMonad.bind c1 c2) X" and eq: "c=c2 a"
  shows "safeExec P' c X"
  using safeExec_bind_reta[OF H pre] eq by simp

lemma safeExec_bind_partial_target:
  fixes c1 c1' c2 P P' c
  assumes H: "\<And>X. safeExec P c1 X \<Longrightarrow> safeExec P' c1' X"
    and pre: "safeExec P (StateRelMonad.bind c1 c2) X"
    and eq: "c=StateRelMonad.bind c1' c2"
  shows "safeExec P' c X"
  using H[of "\<lambda>a. weakestpre (c2 a) X"] pre
  by (simp add: eq safeExec_def safe_def wp_bind)

lemma safeExec_bind':
  fixes c1 c2 P P'
  assumes H: "\<And>X. safeExec P c1 X \<Longrightarrow> \<exists>a. safeExec P' (StateRelMonad.ret a) X"
    and pre: "safeExec P (StateRelMonad.bind c1 c2) X"
  shows "\<exists>a. safeExec P' (c2 a) X"
  using H[of "\<lambda>a. weakestpre (c2 a) X"] pre
  by (simp add: safeExec_def safe_def wp_bind wp_ret)

lemma safeExec_bind:
  fixes c1 c2 P X
  assumes H: "safeExec P (StateRelMonad.bind c1 c2) X"
  shows "\<exists>X'. safeExec P c1 X' \<and>
    (\<forall>P' a. safeExec P' (StateRelMonad.ret a) X' \<longrightarrow> safeExec P' (c2 a) X)"
  apply (rule exI[where x="\<lambda>a. weakestpre (c2 a) X"])
  using H by (simp add: safeExec_def safe_def wp_bind wp_ret)

lemma safeExec_bind_high:
  fixes a Q P c1 c2 X
  shows "safeExec P (StateRelMonad.bind c1 c2) X \<Longrightarrow> (\<And>s. P s \<Longrightarrow> \<exists>t. c1 s a t \<and> Q a t) \<Longrightarrow> safeExec (Q a) (c2 a) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.bind_def; blast)

lemma safeExec_bind_unit:
  fixes Q P c1 c2 X
  shows "safeExec P (StateRelMonad.bind c1 (\<lambda>_. c2)) X \<Longrightarrow> (\<And>s. P s \<Longrightarrow> \<exists>t. c1 s () t \<and> Q t) \<Longrightarrow> safeExec Q c2 X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.bind_def; blast)

lemma safeExec_conseq:
  fixes P' P c X
  shows "safeExec P c X \<Longrightarrow> (\<And>s. P s \<Longrightarrow> P' s) \<Longrightarrow> safeExec P' c X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def ; blast)

lemma safeExec_test_bind:
  fixes Q c P X
  shows "Q \<Longrightarrow> safeExec P (StateRelMonad.bind (test' Q) (\<lambda>_. c)) X \<Longrightarrow> safeExec P c X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def test'_def StateRelMonad.bind_def; blast)

lemma safeExec_testst_bind:
  fixes Q c P X
  shows "(\<And>s. P s \<Longrightarrow> Q s) \<Longrightarrow> safeExec P (StateRelMonad.bind (test Q) (\<lambda>_. c)) X \<Longrightarrow> safeExec P c X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def test_def StateRelMonad.bind_def; blast)

lemma safeExec_any_bind:
  fixes Q c P X a
  shows "safeExec P (StateRelMonad.bind (any Q) c) X \<Longrightarrow> safeExec P (c a) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def any_def StateRelMonad.bind_def; blast)

lemma safeExec_get_bind:
  fixes a Pa P c X
  shows "(\<And>s. P s \<Longrightarrow> Pa s a) \<Longrightarrow> safeExec P (StateRelMonad.bind (get Pa) c) X \<Longrightarrow> safeExec P (c a) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def get_def StateRelMonad.bind_def; blast)

lemma safeExec_get'_bind:
  fixes f a P c X
  shows "(\<And>s. P s \<Longrightarrow> a=f s) \<Longrightarrow> safeExec P (StateRelMonad.bind (get' f) c) X \<Longrightarrow> safeExec P (c a) X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def get'_def get_def StateRelMonad.bind_def; blast)

lemma safeExec_update'_bind:
  fixes f P c X
  shows "safeExec P (StateRelMonad.bind (update' f) (\<lambda>_. c)) X \<Longrightarrow> safeExec (\<lambda>s. \<exists>s0. s=f s0 \<and> P s0) c X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def update'_def update_def StateRelMonad.bind_def; blast)

lemma safeExec_update_bind:
  fixes R P c X
  shows "(\<And>s. P s \<Longrightarrow> \<exists>t. R s t) \<Longrightarrow> safeExec P (StateRelMonad.bind (update R) (\<lambda>_. c)) X \<Longrightarrow> safeExec (\<lambda>s. \<exists>s0. R s0 s \<and> P s0) c X"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def update_def StateRelMonad.bind_def; blast)

lemma safeExec_monad_Atrue_finnal:
  fixes m
  shows "safeExec ATrue (m::(unit,'a) program) (\<lambda>r t. m () r t)"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def ATrue_def; blast)

lemma safeExec_ret_Atrue_finnal:
  fixes m l s
  shows "safeExec ATrue (StateRelMonad.ret l) (\<lambda>r t. m s r t) \<Longrightarrow> \<exists>t. m s l t"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def ATrue_def StateRelMonad.ret_def; blast)

lemma safeExec_ret:
  fixes a P X
  shows "safeExec P (StateRelMonad.ret a) X \<Longrightarrow> \<exists>s. P s \<and> X a s"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.ret_def; blast)

lemma safeExec_ret_tt:
  fixes P X
  shows "safeExec P (StateRelMonad.ret ()) (\<lambda>_. X) \<Longrightarrow> \<exists>s. P s \<and> X s"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def StateRelMonad.ret_def; blast)

lemma safeExec_programrefine_impl_Proper:
  fixes P
  shows "Proper ((\<le>) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<lambda>p q. q \<longrightarrow> p))) (safeExec P)"
  by (auto simp: Proper_def respectful_def safeExec_def safe_def weakestpre_def le_fun_def le_bool_def; blast)

lemma safeExec_X_subset_impl_Proper:
  fixes P
  shows "Proper ((=) \<Rightarrow>\<^sub>r ((\<le>) \<Rightarrow>\<^sub>r (\<longrightarrow>))) (safeExec P)"
  by (auto simp: Proper_def respectful_def safeExec_def safe_def weakestpre_def le_fun_def le_bool_def; blast)

lemma safeExec_programequiv_iff_Proper:
  fixes P
  shows "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) (safeExec P)"
  by (auto simp: Proper_def respectful_def ; blast)

lemma safeExec_programequiv_iff_Proper':
  fixes P
  shows "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) (safeExec P)"
  by (auto simp: Proper_def respectful_def ; blast)

lemma hseval_programequiv_Proper:
  "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))))) hs_eval"
  by (auto simp: Proper_def respectful_def ; blast)

lemma hseval_programequiv_Proper':
  "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))))) hs_eval"
  by (auto simp: Proper_def respectful_def ; blast)

lemma program_para_equiv:
  fixes f1 f2 x
  shows "f1=f2 \<Longrightarrow> f1 x=f2 x"
  by (auto simp: hs_eval_def safeExec_def safe_def weakestpre_def ; blast)

lemma dictionary_highret_eval2:
  "hs_eval (Monad.ret state_rel_monad a) P P a"
  by (simp add: state_rel_monad_def highret_eval2)
lemma abs_test_bind_rule:
  assumes test: Q and continuation: "hs_eval (f ()) P R a"
  shows "hs_eval (Monad.bind state_rel_monad (test' Q) f) P R a"
  unfolding state_rel_monad_def
  apply (simp only: Monad.dictionary_bind)
  apply (rule hsevalbind_derive'[where P'=P and a="()"])
   apply (rule hsevaltest_derive[OF test])
  by (rule continuation)
lemmas source_safe_test = safeExec_test_bind[folded dictionary_bind_evaluation]
lemmas source_safe_testst = safeExec_testst_bind[folded dictionary_bind_evaluation]
lemmas source_highstepbind = highstepbind_derive[folded dictionary_bind_evaluation]
method_setup "__prove_by_one_abs_step" = \<open>
  Args.term >> Monad_Safe_Methods.one_abs_step @{const_name safeExec} @{thm source_highstepbind}
\<close> "Use the supplied return value and clear the consumed source hypothesis in the resulting case"
method_setup prove_by_one_abs_step = \<open>
  Args.term >> Monad_Safe_Methods.one_abs_step @{const_name safeExec} @{thm source_highstepbind}
\<close> "Perform one source abstract bind step with an explicit return value"
method abs_choice_left = (StateRelBasic.prog_nf, rule hsevalchoice_left_derive)
method abs_choice_right = (StateRelBasic.prog_nf, rule hsevalchoice_right_derive)
method abs_test_step = (rule hsevaltest_derive | rule abs_test_bind_rule)
method abs_ret_step = (rule highret_eval2 | rule dictionary_highret_eval2)
method_setup safe_step = \<open>
  Scan.lift Args.name >>
    Monad_Safe_Methods.case_method @{thms StateRelBasic.prog_nf_equations}
      [Monad_Safe_Methods.Guard @{thm source_safe_test},
       Monad_Safe_Methods.Guard @{thm source_safe_testst}]
      [Monad_Safe_Methods.Guard @{thm source_safe_test},
       Monad_Safe_Methods.Guard @{thm source_safe_testst}]
\<close> "Transform the selected source hypothesis, exposing exact residual branch contexts as cases"
method_setup safe_choice_l = \<open>
  Scan.lift Args.name >>
    Monad_Safe_Methods.case_method @{thms StateRelBasic.prog_nf_equations}
      [Monad_Safe_Methods.Guard @{thm source_safe_test},
       Monad_Safe_Methods.Guard @{thm source_safe_testst}]
      [Monad_Safe_Methods.Choose @{thm safeExec_choice_l}]
\<close> "Transform the selected source hypothesis, exposing exact residual branch contexts as cases"
method_setup safe_choice_r = \<open>
  Scan.lift Args.name >>
    Monad_Safe_Methods.case_method @{thms StateRelBasic.prog_nf_equations}
      [Monad_Safe_Methods.Guard @{thm source_safe_test},
       Monad_Safe_Methods.Guard @{thm source_safe_testst}]
      [Monad_Safe_Methods.Choose @{thm safeExec_choice_r}]
\<close> "Transform the selected source hypothesis, exposing exact residual branch contexts as cases"
method_setup safe_equiv = \<open>
  Scan.succeed (Monad_Methods.safe_equiv_method @{const_name safeExec} @{thm safeExec_proequiv})
\<close> "Use a matching safeExec hypothesis, leaving program equivalence when unsolved"

lemma vertical_composition_rule:
  fixes P1 P2 c Q a
  assumes H: "\<And>X. safeExec P1 c X \<Longrightarrow> safeExec P2 (StateRelMonad.ret a) X"
    and hoare: "Hoare P1 c Q" and inhabited: "\<exists>s. P1 s"
  shows "\<exists>t. Q a t \<and> P2 t"
proof -
  have start: "safeExec P1 c Q"
    using hoare inhabited unfolding safeExec_def safe_def weakestpre_def Hoare_def by blast
  show ?thesis using safeExec_ret[OF H[OF start]] by blast
qed

lemma safeExec_result_state:
  "(\<exists>s. P s) \<Longrightarrow> safeExec P c (result_state P c)"
  unfolding safeExec_def safe_def weakestpre_def result_state_def by blast

lemma Hoare_result_state:
  "Hoare P c Q \<Longrightarrow> result_state P c \<le> Q"
  unfolding Hoare_def result_state_def le_fun_def le_bool_def by blast

lemma Hoare_safeexec_compose:
  "Hoare P1 c Q \<Longrightarrow> safeExec P2 (StateRelMonad.ret a) (c s) \<Longrightarrow>
   P1 s \<Longrightarrow> (\<exists>t. Q a t \<and> P2 t)"
  unfolding Hoare_def safeExec_def safe_def weakestpre_def StateRelMonad.ret_def by blast

lemma Hoare_safeexec_imply_compose:
  fixes P1 P2 c Q a
  assumes H: "Hoare P1 c Q"
    and step: "safeExec P1 c Q \<Longrightarrow> safeExec P2 (StateRelMonad.ret a) Q"
    and inhabited: "\<exists>s. P1 s"
  shows "\<exists>t. Q a t \<and> P2 t"
proof -
  have start: "safeExec P1 c Q"
    using H inhabited unfolding safeExec_def safe_def weakestpre_def Hoare_def by blast
  show ?thesis using safeExec_ret[OF step[OF start]] by blast
qed


abbreviation (input) hs_eval_view where "hs_eval_view P c Q a \<equiv> hs_eval c P Q a"
abbreviation (input) hs_eval_any_view where "hs_eval_any_view P c Q \<equiv> (\<exists>a. hs_eval c P Q a)"
bundle safety_syntax
begin
notation hs_eval_view ("(_ -@ _ -~> _ # _)" [71,71,71,71] 70)
  and hs_eval_any_view ("(_ -@ _ --> _)" [71,71,71] 70)
end

local_setup \<open>Monad_Methods.register_methods "StateRel"
  [("splits", "safeexec_lib.splits"),
   ("abs_choice_left", "safeexec_lib.abs_choice_left"),
   ("abs_choice_right", "safeexec_lib.abs_choice_right"),
   ("abs_ret_step", "safeexec_lib.abs_ret_step"),
   ("abs_test_step", "safeexec_lib.abs_test_step"),
   ("safe_equiv", "safeexec_lib.safe_equiv"),
   ("safe_step", "safeexec_lib.safe_step"),
   ("safe_choice_l", "safeexec_lib.safe_choice_l"),
   ("safe_choice_r", "safeexec_lib.safe_choice_r"),
   ("__prove_by_one_abs_step", "safeexec_lib.__prove_by_one_abs_step"),
   ("prove_by_one_abs_step", "safeexec_lib.prove_by_one_abs_step")]\<close>

unbundle no proper_relation_syntax

end
