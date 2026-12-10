theory MonadErrHoare
  imports "./MonadErrBasic" "./MonadErrLoop"
begin

unbundle proper_relation_syntax


definition Hoare :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,'a) program \<Rightarrow> ('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> bool" where
  "Hoare P c Q \<longleftrightarrow>
    (\<forall>a s1 s2. P s1 \<longrightarrow> MonadErr.nrm c s1 a s2 \<longrightarrow> Q a s2) \<and>
    (\<forall>s. P s \<longrightarrow> MonadErr.err c s \<longrightarrow> False)"

lemma Hoare_nrmD:
  "Hoare P c Q \<Longrightarrow> P s \<Longrightarrow> MonadErr.nrm c s a t \<Longrightarrow> Q a t"
  unfolding Hoare_def by blast

lemma Hoare_noerrD:
  "Hoare P c Q \<Longrightarrow> P s \<Longrightarrow> \<not> MonadErr.err c s"
  unfolding Hoare_def by blast

lemma Hoare_proequiv:
  fixes c1 c2 P Q
  shows "ProgramPO.equiv c1 c2 \<Longrightarrow> Hoare P c1 Q \<Longrightarrow> Hoare P c2 Q"
  by (auto simp: Hoare_def program_equiv_is_record_equality; blast)

lemma Hoare_programequiv_iff_Proper:
  fixes P
  shows "Proper (ProgramPO.equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) (Hoare P)"
  by (auto simp: Proper_def respectful_def program_equiv_is_record_equality; blast)

lemma Hoare_setsequiv_iff_Proper:
  "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>)))) Hoare"
  by (auto simp: Proper_def respectful_def ; blast)

lemma Hoare_bind:
  fixes P Q R c1 c2
  assumes first: "Hoare P c1 Q" and second: "\<And>a. Hoare (Q a) (c2 a) R"
  shows "Hoare P (MonadErr.bind c1 c2) R"
proof -
  have normal: "R b en" if pre: "P st" and run: "MonadErr.nrm (MonadErr.bind c1 c2) st b en" for st b en
  proof -
    obtain a mid where one: "MonadErr.nrm c1 st a mid" and two: "MonadErr.nrm (c2 a) mid b en"
      using run by (auto simp: bind_nrm_iff)
    have q: "Q a mid" by (rule Hoare_nrmD[OF first pre one])
    show ?thesis by (rule Hoare_nrmD[OF second q two])
  qed
  have noerr: "\<not> MonadErr.err (MonadErr.bind c1 c2) st" if pre: "P st" for st
  proof
    assume err: "MonadErr.err (MonadErr.bind c1 c2) st"
    consider (initial_error) "MonadErr.err c1 st"
      | (later_error) a mid where "MonadErr.nrm c1 st a mid" "MonadErr.err (c2 a) mid"
      using err by (auto simp: bind_err_iff)
    then show False
    proof cases
      case initial_error
      then show ?thesis using Hoare_noerrD[OF first pre] by blast
    next
      case (later_error a mid)
      have q: "Q a mid" by (rule Hoare_nrmD[OF first pre later_error(1)])
      show ?thesis using Hoare_noerrD[OF second q] later_error(2) by blast
    qed
  qed
  show ?thesis using normal noerr unfolding Hoare_def by blast
qed

lemma Hoare_assert:
  fixes P Q
  shows "Q \<Longrightarrow> Hoare P (assert Q) (\<lambda>_. P)"
  by (auto simp: Hoare_def assert_def; blast)

lemma Hoare_assertS:
  fixes P Q
  shows "(\<And>s. P s \<Longrightarrow> Q s) \<Longrightarrow> Hoare P (assertS Q) (\<lambda>_. P)"
  by (auto simp: Hoare_def assertS_def; blast)

lemma Hoare_any:
  fixes P
  shows "Hoare P (any A) (\<lambda>_. P)"
  by (auto simp: Hoare_def any_def; blast)

lemma Hoare_any_bind:
  fixes P f Q
  shows "(\<And>a. Hoare P (f a) Q) \<Longrightarrow> Hoare P (MonadErr.bind (any A) f) Q"
  by (auto simp: Hoare_def any_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def; blast)

lemma Hoare_get:
  fixes P Pa
  shows "Hoare P (get Pa) (\<lambda>a s2. Pa s2 a \<and> P s2)"
  by (auto simp: Hoare_def get_def; blast)

lemma Hoare_update:
  fixes P Q
  shows "Hoare P (update Q) (\<lambda>a s2. \<exists>s1. Q s1 s2 \<and> P s1)"
  by (auto simp: Hoare_def update_def; blast)

lemma Hoare_conseq:
  fixes P1 P2 f Q1 Q2
  shows "(\<And>s. P1 s \<Longrightarrow> P2 s) \<Longrightarrow> (\<And>b s. Q2 b s \<Longrightarrow> Q1 b s) \<Longrightarrow> Hoare P2 f Q2 \<Longrightarrow> Hoare P1 f Q1"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_spec_derivation:
  fixes P c Q SpecP SpecQ
  assumes specs: "\<And>l. Hoare (SpecP l) c (SpecQ l)"
    and cover: "\<And>st. P st \<Longrightarrow> \<exists>l. SpecP l st"
    and derive: "\<And>st a en. P st \<Longrightarrow> (\<And>l. SpecP l st \<Longrightarrow> SpecQ l a en) \<Longrightarrow> Q a en"
  shows "Hoare P c Q"
proof -
  have normal: "Q a en" if pre: "P st" and run: "MonadErr.nrm c st a en" for st a en
  proof (rule derive[OF pre])
    fix l
    assume "SpecP l st"
    then show "SpecQ l a en" by (rule Hoare_nrmD[OF specs _ run])
  qed
  have noerr: "\<not> MonadErr.err c st" if pre: "P st" for st
  proof -
    obtain l where "SpecP l st" using cover[OF pre] by blast
    then show ?thesis by (rule Hoare_noerrD[OF specs])
  qed
  show ?thesis using normal noerr unfolding Hoare_def by blast
qed

lemma Hoare_implies:
  fixes P P' P0 c Q
  shows "(\<And>s. P s \<Longrightarrow> P0 \<and> P' s) \<Longrightarrow> (P0 \<Longrightarrow> Hoare P' c Q) \<Longrightarrow> Hoare P c Q"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_unit_pre:
  fixes P c Q
  shows "(P \<Longrightarrow> Hoare (\<lambda>_. True) (c::(unit,'a) program) Q) \<Longrightarrow> Hoare (\<lambda>_. P) c Q"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_cons_pre:
  fixes P P' c Q
  shows "(\<And>s. P' s \<Longrightarrow> P s) \<Longrightarrow> Hoare P c Q \<Longrightarrow> Hoare P' c Q"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_cons_post:
  fixes P c Q Q'
  shows "(\<And>a s. Q a s \<Longrightarrow> Q' a s) \<Longrightarrow> Hoare P c Q \<Longrightarrow> Hoare P c Q'"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_choice:
  fixes P c1 c2 Q
  shows "Hoare P c1 Q \<Longrightarrow> Hoare P c2 Q \<Longrightarrow> Hoare P (choice c1 c2) Q"
  by (auto simp: Hoare_def choice_def; blast)

lemma Hoare_choice_disj:
  fixes P c1 c2 Q1 Q2
  shows "Hoare P c1 Q1 \<Longrightarrow> Hoare P c2 Q2 \<Longrightarrow> Hoare P (choice c1 c2) (\<lambda>a s. Q1 a s \<or> Q2 a s)"
  by (auto simp: Hoare_def choice_def; blast)

lemma Hoare_assume':
  fixes P Q
  shows "Hoare P (testPure Q) (\<lambda>_ s. P s \<and> Q)"
  by (auto simp: Hoare_def testPure_def; blast)

lemma Hoare_assume_bind:
  fixes P1 P2 c Q
  shows "(P2 \<Longrightarrow> Hoare P1 c Q) \<Longrightarrow> Hoare P1 (MonadErr.bind (testPure P2) (\<lambda>_. c)) Q"
  by (auto simp: Hoare_def testPure_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def; blast)

lemma Hoare_assumeS:
  fixes P1 P2
  shows "Hoare P1 (test P2) (\<lambda>_ s. P1 s \<and> P2 s)"
  by (auto simp: Hoare_def test_def; blast)

lemma Hoare_assumeS_bind:
  fixes P1 P2 c Q
  shows "Hoare (\<lambda>s. P1 s \<and> P2 s) c Q \<Longrightarrow> Hoare P1 (MonadErr.bind (test P2) (\<lambda>_. c)) Q"
  by (auto simp: Hoare_def test_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def; blast)

lemma Hoare_assert_bind:
  fixes P P' c Q
  shows "(\<And>s. P s \<Longrightarrow> P') \<Longrightarrow> (P' \<Longrightarrow> Hoare P c Q) \<Longrightarrow> Hoare P (MonadErr.bind (assert P') (\<lambda>_. c)) Q"
  by (auto simp: Hoare_def assert_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def; blast)

lemma Hoare_assertS_bind:
  fixes P Q c R
  shows "(\<And>s. P s \<Longrightarrow> Q s) \<Longrightarrow> (Hoare P (MonadErr.bind (assertS Q) (\<lambda>_. c)) R \<longleftrightarrow> Hoare P c R)"
  by (auto simp: Hoare_def assertS_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def; blast)

lemma Hoare_step:
  fixes P f
  shows "(\<And>s. P s \<Longrightarrow> \<not> MonadErr.err f s) \<Longrightarrow> Hoare P f (\<lambda>a s2. \<exists>s1. MonadErr.nrm f s1 a s2 \<and> P s1)"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_state_intro:
  fixes P c Q
  shows "(\<And>s0. P s0 \<Longrightarrow> Hoare (\<lambda>s. s=s0) c Q) \<Longrightarrow> Hoare P c Q"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_ret:
  fixes P a Q
  shows "(\<And>s. P s \<Longrightarrow> Q a s) \<Longrightarrow> Hoare P (MonadErr.ret a) Q"
  by (auto simp: Hoare_def MonadErr.ret_def; blast)

lemma Hoare_post_true:
  fixes P c
  shows "(\<And>s. P s \<Longrightarrow> \<not> MonadErr.err c s) \<Longrightarrow> Hoare P c (\<lambda>_ _. True)"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_progrefine:
  fixes c1 c2 P Q
  shows "MonadErr.nrm c2 \<le> MonadErr.nrm c1 \<Longrightarrow> MonadErr.err c2 \<le> MonadErr.err c1 \<Longrightarrow> Hoare P c1 Q \<Longrightarrow> Hoare P c2 Q"
  by (auto simp: Hoare_def le_fun_def le_bool_def; blast)

lemma Hoare_equiv_iff:
  fixes P c1 c2 Q
  shows "ProgramPO.equiv c1 c2 \<Longrightarrow> (Hoare P c1 Q \<longleftrightarrow> Hoare P c2 Q)"
  by (auto simp: Hoare_def program_equiv_is_record_equality; blast)

lemma Hoare_step_s:
  fixes s0 c
  shows "\<not> MonadErr.err c s0 \<Longrightarrow> Hoare (\<lambda>s. s=s0) c (\<lambda>a s1. MonadErr.nrm c s0 a s1)"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_assume_s:
  fixes s0 Q
  shows "Q s0 \<Longrightarrow> Hoare (\<lambda>s. s=s0) (test Q) (\<lambda>_ s1. s1=s0 \<and> Q s0)"
  by (auto simp: Hoare_def test_def; blast)

definition continue_case :: "('a,'b) CntOrBrk \<Rightarrow> ('s,'a) program" where
  "continue_case x = (case x of by_continue a \<Rightarrow> MonadErr.ret a | by_break _ \<Rightarrow> ProgramPO.bot)"

definition break_case :: "('a,'b) CntOrBrk \<Rightarrow> ('s,'b) program" where
  "break_case x = (case x of by_continue _ \<Rightarrow> ProgramPO.bot | by_break b \<Rightarrow> MonadErr.ret b)"

lemma Hoare_cnt_cnt:
  "(\<And>s. P s \<Longrightarrow> Q a s) \<Longrightarrow> Hoare P (continue_case (by_continue a)) Q"
  by (simp add: continue_case_def Hoare_ret)

lemma Hoare_brk_brk:
  "(\<And>s. P s \<Longrightarrow> Q b s) \<Longrightarrow> Hoare P (break_case (by_break b)) Q"
  by (simp add: break_case_def Hoare_ret)

lemma Hoare_brk_cnt: "Hoare P (break_case (by_continue a)) Q"
  by (simp add: break_case_def Hoare_def ProgramPO.bot_def)

lemma Hoare_cnt_brk: "Hoare P (continue_case (by_break b)) Q"
  by (simp add: continue_case_def Hoare_def ProgramPO.bot_def)

lemma Hoare_sum:
  fixes P c Q R
  assumes C: "Hoare P (MonadErr.bind c continue_case) Q"
    and B: "Hoare P (MonadErr.bind c break_case) R"
  shows "Hoare P c (\<lambda>x s. case x of by_continue a \<Rightarrow> Q a s | by_break b \<Rightarrow> R b s)"
proof -
  have normal: "(case x of by_continue a \<Rightarrow> Q a en | by_break b \<Rightarrow> R b en)"
    if pre: "P st" and run: "MonadErr.nrm c st x en" for st x en
  proof (cases x)
    case (by_continue a)
    have cb: "MonadErr.nrm (MonadErr.bind c continue_case) st a en"
      using run[unfolded by_continue]
      by (auto simp: MonadErr.bind_def MonadErr.nrm_nrm_def continue_case_def MonadErr.ret_def
        intro!: exI[where x="by_continue a"] exI[where x=en])
    have "Q a en" by (rule Hoare_nrmD[OF C pre cb])
    then show ?thesis by (simp add: by_continue)
  next
    case (by_break b)
    have cb: "MonadErr.nrm (MonadErr.bind c break_case) st b en"
      using run[unfolded by_break]
      by (auto simp: MonadErr.bind_def MonadErr.nrm_nrm_def break_case_def MonadErr.ret_def
        intro!: exI[where x="by_break b"] exI[where x=en])
    have "R b en" by (rule Hoare_nrmD[OF B pre cb])
    then show ?thesis by (simp add: by_break)
  qed
  have noerr: "\<not> MonadErr.err c st" if "P st" for st
    using Hoare_noerrD[OF C that] by (simp add: bind_err_iff)
  show ?thesis using normal noerr unfolding Hoare_def by blast
qed

lemma Hoare_conj:
  fixes P c Q R
  shows "Hoare P c Q \<Longrightarrow> Hoare P c R \<Longrightarrow> Hoare P c (\<lambda>a s. Q a s \<and> R a s)"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_disj:
  fixes P1 P2 f Q
  shows "Hoare P1 f Q \<Longrightarrow> Hoare P2 f Q \<Longrightarrow> Hoare (\<lambda>s. P1 s \<or> P2 s) f Q"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_pre_ex:
  fixes P f Q
  shows "(\<And>x. Hoare (P x) f Q) \<Longrightarrow> Hoare (\<lambda>s. \<exists>x. P x s) f Q"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_stateless:
  fixes P c Q
  shows "(P \<Longrightarrow> Hoare (\<lambda>_. True) c Q) \<Longrightarrow> Hoare (\<lambda>_. P) c Q"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_stateless':
  fixes P P' c Q
  shows "(P \<Longrightarrow> Hoare P' c Q) \<Longrightarrow> Hoare (\<lambda>s. P' s \<and> P) c Q"
  by (auto simp: Hoare_def ; blast)

lemma Hoare_bot:
  fixes P Q
  shows "Hoare P ProgramPO.bot Q"
  by (auto simp: Hoare_def ProgramPO.bot_def; blast)

lemma Hoare_update_bind:
  fixes P f c Q
  shows "(\<And>s1. P s1 \<Longrightarrow> Hoare (\<lambda>s2. f s1 s2) c Q) \<Longrightarrow> Hoare P (MonadErr.bind (update f) (\<lambda>_. c)) Q"
  by (auto simp: Hoare_def update_def MonadErr.bind_def MonadErr.nrm_nrm_def MonadErr.nrm_err_def; blast)

lemma Hoare_update_s:
  fixes s0 f
  shows "Hoare (\<lambda>s. s=s0) (update f) (\<lambda>_ s1. f s0 s1)"
  by (auto simp: Hoare_def update_def; blast)

lemma Hoare_update':
  fixes s0 f
  shows "Hoare (\<lambda>s. s=s0) (update' f) (\<lambda>_ s1. s1=f s0)"
  by (auto simp: Hoare_def update'_def update_def; blast)

lemma Hoare_get_s:
  fixes s0 Pa
  shows "Hoare (\<lambda>s. s=s0) (get Pa) (\<lambda>a s1. s1=s0 \<and> Pa s0 a)"
  by (auto simp: Hoare_def get_def; blast)

lemma Hoare_get':
  fixes s0 fa
  shows "Hoare (\<lambda>s. s=s0) (get' fa) (\<lambda>a s1. s1=s0 \<and> a=fa s0)"
  by (auto simp: Hoare_def get'_def get_def; blast)


lemma dictionary_bind_assoc:
  "Monad.bind state_rel_monad (Monad.bind state_rel_monad c f) g =
    Monad.bind state_rel_monad c (\<lambda>a. Monad.bind state_rel_monad (f a) g)"
  by (simp add: state_rel_monad_def bind_assoc[unfolded program_equiv_is_record_equality])
lemma dictionary_bind_ret_l:
  "Monad.bind state_rel_monad (Monad.ret state_rel_monad a) f = f a"
  by (simp add: state_rel_monad_def bind_ret_l[unfolded program_equiv_is_record_equality])
lemma dictionary_bind_ret_r:
  "Monad.bind state_rel_monad c (Monad.ret state_rel_monad) = c"
  by (simp add: state_rel_monad_def bind_ret_r[unfolded program_equiv_is_record_equality])
lemmas monad_law_equations = dictionary_bind_assoc dictionary_bind_ret_l dictionary_bind_ret_r
lemma stateless_pure_object_rule:
  "(P \<longrightarrow> Hoare (\<lambda>_. True) c Q) \<Longrightarrow> Hoare (\<lambda>_. P) c Q"
  by (rule Hoare_stateless) auto
lemma stateless_conj_object_rule:
  "(P \<longrightarrow> Hoare P' c Q) \<Longrightarrow> Hoare (\<lambda>s. P' s \<and> P) c Q"
  by (rule Hoare_stateless') auto
lemma dictionary_Hoare_bind:
  assumes first: "Hoare P c Q" and second: "\<And>a. Hoare (Q a) (f a) R"
  shows "Hoare P (Monad.bind state_rel_monad c f) R"
  unfolding state_rel_monad_def
  by (simp only: Monad.dictionary_bind; rule Hoare_bind[OF first second])
method_setup hoare_bind = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (fn i => FIRST [resolve_tac ctxt [@{thm Hoare_bind}] i,
      resolve_tac ctxt [@{thm dictionary_Hoare_bind}] i] THEN resolve_tac ctxt [first] i))
\<close> "Apply a supplied error-monad specification to the first bind component"
method_setup hoare_bind' = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (SELECT_GOAL (let val i = 1 in FIRST [resolve_tac ctxt [@{thm Hoare_bind}] i,
      resolve_tac ctxt [@{thm dictionary_Hoare_bind}] i] THEN
      resolve_tac ctxt [first] i THEN
      ALLGOALS (simp_tac (put_simpset HOL_basic_ss ctxt addsimps
        @{thms unit_all_eq1 unit_all_eq2})) end)))
\<close> "Unit-continuation variant of the supplied first-component rule"
method hoare_conj =
  ((match conclusion in "Hoare _ _ (\<lambda>a s. _ \<and> _)" \<Rightarrow>
    \<open>rule Hoare_conj; (hoare_conj?)\<close>)
  | (match conclusion in "Hoare _ _ _" \<Rightarrow> \<open>rule Hoare_cons_pre\<close>))
method hoare_intros = (rule Hoare_pre_ex)
method stateless_intros =
  (((rule stateless_pure_object_rule | rule stateless_conj_object_rule)+)?, (intro allI impI)?)
lemmas source_hoare_macros = continue_def[folded dictionary_ret_evaluation]
  break_def[folded dictionary_ret_evaluation]
method_setup source_hoare_unfold = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms source_hoare_macros}))
\<close> "Unfold source error-monad continue and break macros"
method_setup source_hoare_assoc = \<open>
  Scan.succeed (Monad_Methods.loop_method @{thms prog_nf_dictionary_assoc} NONE)
\<close> "Rewrite one source associativity instance"
method_setup source_hoare_choice_bind = \<open>
  Scan.succeed (Monad_Methods.loop_method @{thms prog_nf_dictionary_choice} NONE)
\<close> "Rewrite one source choice instance"
method_setup source_hoare_return_bind = \<open>
  Scan.succeed (Monad_Methods.loop_method @{thms prog_nf_dictionary_ret} NONE)
\<close> "Rewrite one source left-unit instance"
method_setup source_hoare_cases = \<open>
  Scan.succeed (Monad_Methods.program_cases_method @{const_name Hoare})
\<close> "Destruct exactly the program-head match scrutinee"
lemmas dictionary_Hoare_assume_bind = Hoare_assume_bind[folded dictionary_bind_evaluation]
lemmas dictionary_Hoare_assumeS_bind = Hoare_assumeS_bind[folded dictionary_bind_evaluation]
lemmas dictionary_Hoare_assert_bind = Hoare_assert_bind[folded dictionary_bind_evaluation]
lemma dictionary_Hoare_ret:
  "(\<And>s. P s \<Longrightarrow> Q a s) \<Longrightarrow> Hoare P (Monad.ret state_rel_monad a) Q"
  by (auto simp: state_rel_monad_def Hoare_def MonadErr.ret_def)
method hoare_step =
  (source_hoare_unfold,
   ((match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (Monad.bind state_rel_monad _ _) _) _" \<Rightarrow>
      \<open>source_hoare_assoc, (hoare_step?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (choice _ _) _) _" \<Rightarrow>
      \<open>source_hoare_choice_bind, (hoare_step?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (Monad.ret state_rel_monad _) _) _" \<Rightarrow>
      \<open>source_hoare_return_bind\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (testPure _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assume_bind\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (test _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assumeS_bind\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (assert _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assert_bind\<close>)
   | (match conclusion in "Hoare _ (choice _ _) _" \<Rightarrow> \<open>rule Hoare_choice\<close>)
   | (match conclusion in "Hoare _ (Monad.ret state_rel_monad _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_ret\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_cnt_cnt\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_cnt_brk\<close>)
   | (match conclusion in "Hoare _ (break_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_brk_cnt\<close>)
   | (match conclusion in "Hoare _ (break_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_brk_brk\<close>)
   | (source_hoare_cases; hoare_step)); Monad.source_auto)
method hoare_auto =
  (source_hoare_unfold,
   ((match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (Monad.bind state_rel_monad _ _) _) _" \<Rightarrow>
      \<open>source_hoare_assoc, (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (choice _ _) _) _" \<Rightarrow>
      \<open>source_hoare_choice_bind, (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (Monad.ret state_rel_monad _) _) _" \<Rightarrow>
      \<open>source_hoare_return_bind; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (assert _) _) _" \<Rightarrow>
      \<open>hoare_bind' Hoare_assert; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (assertS _) _) _" \<Rightarrow>
      \<open>hoare_bind' Hoare_assertS; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (testPure _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assume_bind; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (test _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assumeS_bind; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (assert _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assert_bind; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (choice _ _) _" \<Rightarrow> \<open>rule Hoare_choice; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad _ _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_bind; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.ret state_rel_monad _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_ret\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_cnt_cnt\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_cnt_brk\<close>)
   | (match conclusion in "Hoare _ (break_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_brk_cnt\<close>)
   | (match conclusion in "Hoare _ (break_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_brk_brk\<close>)
   | (source_hoare_cases; (hoare_auto?))); Monad.source_auto)
method hoare_auto_s = hoare_auto
method_setup monad_law = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms monad_law_equations}))
\<close> "Apply error-monad associativity and unit equations, retaining residual goals"
method intro_bound = ((rule ext)?, (intro allI impI)?)
lemmas source_equiv_macros =
  continue_case_def[folded dictionary_ret_evaluation]
  break_case_def[folded dictionary_ret_evaluation]
method_setup source_equiv_unfold = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms source_equiv_macros}))
\<close> "Unfold exactly the source equivalence macros"
lemma dictionary_bind_equiv:
  assumes first: "ProgramPO.equiv c1 c1'"
    and second: "PartialOrder_Setoid.Equiv.equiv (function_equiv program_equiv) c2 c2'"
  shows "ProgramPO.equiv (Monad.bind state_rel_monad c1 c2) (Monad.bind state_rel_monad c1' c2')"
  unfolding dictionary_bind_evaluation
  apply (rule bind_equiv)
  using first second by (auto simp: function_equiv_def program_equiv_def)
lemma source_equiv_refl: "ProgramPO.equiv c c"
  by (simp add: ProgramPO.equiv_def)
lemma source_function_equiv_refl:
  "PartialOrder_Setoid.Equiv.equiv (function_equiv program_equiv) f f"
  by (simp add: function_equiv_def program_equiv_def ProgramPO.equiv_def)
method source_easy =
  (solves \<open>(intro allI impI conjI)?; (assumption | rule refl | rule source_equiv_refl |
    rule source_function_equiv_refl | erule FalseE)\<close>)
method source_equiv_repeat =
  ((MonadErrBasic.prog_nf,
    (source_easy | (rule dictionary_bind_equiv; (source_easy | (intro_bound, source_equiv_repeat)))))?)
method monad_equiv = (source_equiv_unfold, source_equiv_repeat)
method_setup hoare_apply = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (SELECT_GOAL (resolve_tac ctxt [@{thm Hoare_proequiv}] 1 THEN
      resolve_tac ctxt [first] 2 THEN
      ALLGOALS (fn i => SELECT_GOAL
        (NO_CONTEXT_TACTIC ctxt
          (Method.method_cmd ctxt (Token.make_src (@{method monad_equiv}, Position.none) []) ctxt [])) i))))
\<close> "Apply a supplied specification and normalize the source program equivalence"
method_setup hoare_cons_pre = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method (SOME @{thm Hoare_cons_pre}) NONE first)
\<close> "Apply a supplied specification after source consequence rules"
method_setup hoare_cons_post = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method NONE (SOME @{thm Hoare_cons_post}) first)
\<close> "Apply a supplied specification after source consequence rules"
method_setup hoare_cons = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method (SOME @{thm Hoare_cons_pre}) (SOME @{thm Hoare_cons_post}) first)
\<close> "Apply a supplied specification after source consequence rules"

lemma Hoare_BW_fix:
  fixes f P Q a
  assumes step: "\<And>W. (\<And>a. Hoare (P a) (W a) (Q a)) \<Longrightarrow> (\<And>a. Hoare (P a) (f W a) (Q a))"
  shows "Hoare (P a) (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) f a) (Q a)"
proof -
  have finite: "Hoare (P a) (((f ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q a)" for n a
  proof (induction n arbitrary: a)
    case 0
    show ?case by (simp add: Hoare_bot)
  next
    case (Suc n)
    show ?case unfolding funpow.simps comp_apply by (rule step[OF Suc.IH])
  qed
  have "Hoare (P a) (function_Rec f a) (Q a)"
    using finite unfolding Hoare_def function_Rec_nrm function_Rec_err by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

lemma Hoare_BW_fix_logicv:
  fixes f P Q a c
  assumes step: "\<And>W. (\<And>a c. Hoare (P a c) (W a) (Q a c)) \<Longrightarrow> (\<And>a c. Hoare (P a c) (f W a) (Q a c))"
  shows "Hoare (P a c) (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) f a) (Q a c)"
proof -
  have finite: "Hoare (P a c) (((f ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q a c)" for n a c
  proof (induction n arbitrary: a c)
    case 0
    show ?case by (simp add: Hoare_bot)
  next
    case (Suc n)
    show ?case unfolding funpow.simps comp_apply by (rule step[OF Suc.IH])
  qed
  have "Hoare (P a c) (function_Rec f a) (Q a c)"
    using finite unfolding Hoare_def function_Rec_nrm function_Rec_err by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

lemma Hoare_BW_fix_prog:
  fixes f P Q
  assumes step: "\<And>W. Hoare P W Q \<Longrightarrow> Hoare P (f W) Q"
  shows "Hoare P (OmegaFix_Operations.BW_fix oLub_program bot_program f) Q"
proof -
  have finite: "Hoare P ((f ^^ n) ProgramPO.bot) Q" for n
  proof (induction n)
    case 0
    show ?case by (simp add: Hoare_bot)
  next
    case (Suc n)
    show ?case unfolding funpow.simps comp_apply by (rule step[OF Suc.IH])
  qed
  have "Hoare P (program_Rec f) Q"
    using finite unfolding Hoare_def program_Rec_nrm program_Rec_err by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed


lemma function_BW_Hoare_iff:
  "Hoare P (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F a) Q
   \<longleftrightarrow> (\<forall>n. Hoare P (((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) Q)"
proof -
  have "Hoare P (function_Rec F a) Q
    \<longleftrightarrow> (\<forall>n. Hoare P (((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) Q)"
    unfolding Hoare_def function_Rec_nrm function_Rec_err by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

theorem Hoare_BW_fix_logicv_conj':
  fixes F P1 Q1 a c P2 Q2
  assumes known: "\<And>a d. Hoare (P2 a d)
      (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F a) (Q2 a d)"
    and step: "\<And>W. (\<And>a d. Hoare (P2 a d) (W a) (Q2 a d)) \<Longrightarrow>
      (\<And>a c. Hoare (P1 a c) (W a) (Q1 a c)) \<Longrightarrow>
      (\<And>a c. Hoare (P2 a c) (F W a) (Q2 a c)) \<Longrightarrow>
      (\<And>a c. Hoare (P1 a c) (F W a) (Q1 a c))"
  shows "Hoare (P1 a c)
    (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F a) (Q1 a c)"
proof -
  have known_finite: "Hoare (P2 a d) (((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q2 a d)" for n a d
    using known[of a d] unfolding function_BW_Hoare_iff by blast
  have finite: "Hoare (P1 a c) (((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q1 a c)" for n a c
  proof (induction n arbitrary: a c)
    case 0
    show ?case by (simp add: Hoare_bot)
  next
    case (Suc n)
    show ?case unfolding funpow.simps comp_apply
    proof (rule step[OF known_finite Suc.IH])
      fix a c
      show "Hoare (P2 a c) (F ((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q2 a c)"
        using known_finite[of a c "Suc n"] by simp
    qed
  qed
  show ?thesis unfolding function_BW_Hoare_iff using finite by blast
qed


lemma Hoare_whileP:
  fixes cond :: "'s \<Rightarrow> bool" and body :: "('s,unit) program" and P
  assumes body: "Hoare (\<lambda>s. cond s \<and> P s) body (\<lambda>_. P)"
  shows "Hoare P (whileP cond body) (\<lambda>_ s. P s \<and> \<not> cond s)"
  unfolding whileP_def OmegaFix_Operations.Rec_def
proof (rule Hoare_BW_fix_prog)
  fix W :: "('s,unit) program"
  assume W: "Hoare P W (\<lambda>_ s. P s \<and> \<not> cond s)"
  show "Hoare P (whileP_f cond body W) (\<lambda>_ s. P s \<and> \<not> cond s)"
    unfolding whileP_f_def
  proof (rule Hoare_choice)
    show "Hoare P (MonadErr.bind (test cond) (\<lambda>_. MonadErr.bind body (\<lambda>_. W))) (\<lambda>_ s. P s \<and> \<not> cond s)"
      apply (rule Hoare_assumeS_bind)
      apply (rule Hoare_bind[where Q="\<lambda>_. P"])
       apply (rule Hoare_cons_pre[OF _ body])
       apply blast
      apply (rule W)
      done
    show "Hoare P (MonadErr.bind (test (\<lambda>s. \<not> cond s)) (\<lambda>_. MonadErr.ret ())) (\<lambda>_ s. P s \<and> \<not> cond s)"
      by (rule Hoare_assumeS_bind; rule Hoare_ret)
  qed
qed

lemma Hoare_while:
  fixes cond :: "('s,bool) program" and body :: "('s,unit) program" and P
  assumes cond: "Hoare P cond (\<lambda>_. P)" and body: "Hoare P body (\<lambda>_. P)"
  shows "Hoare P (while cond body) (\<lambda>_. P)"
  unfolding while_def OmegaFix_Operations.Rec_def
proof (rule Hoare_BW_fix_prog)
  fix W :: "('s,unit) program"
  assume W: "Hoare P W (\<lambda>_. P)"
  show "Hoare P (while_f cond body W) (\<lambda>_. P)"
    unfolding while_f_def
    apply (rule Hoare_bind[OF cond])
    subgoal for b
      by (cases b; simp only: if_True if_False;
          (rule Hoare_bind[OF body W] | rule Hoare_ret))
    done
qed

lemma Hoare_whileret:
  fixes cond :: "'a \<Rightarrow> ('s,bool) program" and body :: "'a \<Rightarrow> ('s,'a) program" and P a
  assumes cond: "\<And>a. Hoare (P a) (cond a) (\<lambda>_. P a)"
    and body: "\<And>a. Hoare (P a) (body a) P"
  shows "Hoare (P a) (whileret cond body a) P"
  unfolding whileret_def OmegaFix_Operations.Rec_def
proof (rule Hoare_BW_fix[where P=P and Q="\<lambda>_. P"])
  fix W :: "'a \<Rightarrow> ('s,'a) program" and a
  assume W: "\<And>a. Hoare (P a) (W a) P"
  show "Hoare (P a) (whileret_f cond body W a) P"
    unfolding whileret_f_def
    apply (rule Hoare_bind[OF cond])
    subgoal for b
      by (cases b; simp only: if_True if_False;
          (rule Hoare_bind[OF body W] | rule Hoare_ret))
    done
qed

lemma Hoare_whileretP:
  fixes cond :: "'a \<Rightarrow> 's \<Rightarrow> bool" and body :: "'a \<Rightarrow> ('s,'a) program" and P a
  assumes body: "\<And>a. Hoare (\<lambda>s. cond a s \<and> P a s) (body a) P"
  shows "Hoare (P a) (whileretP cond body a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
  unfolding whileretP_def OmegaFix_Operations.Rec_def
proof (rule Hoare_BW_fix[where P=P and Q="\<lambda>_ a s. P a s \<and> \<not> cond a s"])
  fix W :: "'a \<Rightarrow> ('s,'a) program" and a
  assume W: "\<And>a. Hoare (P a) (W a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
  show "Hoare (P a) (whileretP_f cond body W a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
    unfolding whileretP_f_def
    apply (rule Hoare_choice)
     apply (rule Hoare_assumeS_bind)
     apply (rule Hoare_bind[where Q=P])
      apply (rule Hoare_cons_pre[OF _ body])
      apply blast
     apply (rule W)
    apply (rule Hoare_assumeS_bind)
    apply (rule Hoare_ret)
    apply assumption
    done
qed

record ('s,'a,'r,'v) monad_funcspec =
  mFS_lv :: "'v set"
  mFS_pre :: "'a \<Rightarrow> 'v \<Rightarrow> 's \<Rightarrow> bool"
  mFS_Post :: "'a \<Rightarrow> 'v \<Rightarrow> 'r \<Rightarrow> 's \<Rightarrow> bool"

definition mk_mfs where
  "mk_mfs values pre post = \<lparr>mFS_lv=values, mFS_pre=pre, mFS_Post=post\<rparr>"

type_synonym ('s,'a,'r,'v) monad_funcspecs = "('s,'a,'r,'v) monad_funcspec list"

definition monad_sat_funcspec where
  "monad_sat_funcspec m fs \<longleftrightarrow>
    (\<forall>a. \<forall>lv\<in>mFS_lv fs. Hoare (mFS_pre fs a lv) (m a) (mFS_Post fs a lv))"

theorem Hoare_fix_logicv_fspecs:
  fixes F Fspecs fs
  assumes known: "list_all (monad_sat_funcspec (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F)) Fspecs"
    and step: "\<And>W. list_all (monad_sat_funcspec W) Fspecs \<Longrightarrow>
      (\<And>a lv. lv \<in> mFS_lv fs \<Longrightarrow> Hoare (mFS_pre fs a lv) (W a) (mFS_Post fs a lv)) \<Longrightarrow>
      (\<And>a lv. lv \<in> mFS_lv fs \<Longrightarrow> Hoare (mFS_pre fs a lv) (F W a) (mFS_Post fs a lv))"
    and valid: "lv \<in> mFS_lv fs"
  shows "Hoare (mFS_pre fs a lv)
    (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F a) (mFS_Post fs a lv)"
proof -
  have K: "list_all (monad_sat_funcspec ((F ^^ n) (\<lambda>_. ProgramPO.bot))) Fspecs" for n
    using known unfolding list_all_iff monad_sat_funcspec_def function_BW_Hoare_iff by blast
  have I: "\<And>a lv. lv \<in> mFS_lv fs \<Longrightarrow>
    Hoare (mFS_pre fs a lv) (((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) (mFS_Post fs a lv)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_bot)
  next
    case (Suc n) show ?case using step[OF K Suc.IH] Suc.prems by simp
  qed
  show ?thesis unfolding function_BW_Hoare_iff using I valid by blast
qed

lemmas Hoare_Rec = Hoare_BW_fix[folded OmegaFix_Operations.Rec_def]
lemmas Hoare_Rec_prog = Hoare_BW_fix_prog[folded OmegaFix_Operations.Rec_def]
lemmas Hoare_Rec_logicv = Hoare_BW_fix_logicv[folded OmegaFix_Operations.Rec_def]
lemmas Hoare_Rec_logicv_conj' = Hoare_BW_fix_logicv_conj'[folded OmegaFix_Operations.Rec_def]
lemmas Hoare_Rec_fspecs = Hoare_fix_logicv_fspecs[folded OmegaFix_Operations.Rec_def]

lemma funcspec_outside_carrier_unobservable:
  assumes "mFS_lv fs = mFS_lv gs"
    and "\<And>a v. v \<in> mFS_lv fs \<Longrightarrow> mFS_pre fs a v = mFS_pre gs a v"
    and "\<And>a v. v \<in> mFS_lv fs \<Longrightarrow> mFS_Post fs a v = mFS_Post gs a v"
  shows "monad_sat_funcspec m fs \<longleftrightarrow> monad_sat_funcspec m gs"
  using assms unfolding monad_sat_funcspec_def by simp


method_setup hoare_rec = \<open>
  Args.term -- Args.term >> (fn (p,q) =>
    Monad_Methods.instantiate_rule @{thm Hoare_Rec} [("P", p), ("Q", q)])
\<close> "Apply the error function-OmegaFix_Operations.Rec rule with explicit invariant and postcondition family"
method_setup hoare_fix_nolv_auto = \<open>
  Args.typ >> (fn A =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name OmegaFix_Operations.Rec}
      @{const_name OmegaFix_Operations.BW_fix} @{thm OmegaFix_Operations.Rec_def} @{thm Hoare_BW_fix}
      "P" "Q" A NONE)
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_fix_lv_auto = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name OmegaFix_Operations.Rec}
      @{const_name OmegaFix_Operations.BW_fix} @{thm OmegaFix_Operations.Rec_def} @{thm Hoare_BW_fix_logicv}
      "P" "Q" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_fix_lv_auto_conj = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name OmegaFix_Operations.Rec}
      @{const_name OmegaFix_Operations.BW_fix} @{thm OmegaFix_Operations.Rec_def} @{thm Hoare_BW_fix_logicv_conj'}
      "P1" "Q1" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_fix_lv_auto_conj' = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name OmegaFix_Operations.Rec}
      @{const_name OmegaFix_Operations.BW_fix} @{thm OmegaFix_Operations.Rec_def} @{thm Hoare_BW_fix_logicv_conj'}
      "P1" "Q1" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_rec_nolv_auto = \<open>
  Args.typ >> (fn A =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name OmegaFix_Operations.Rec}
      @{const_name OmegaFix_Operations.BW_fix} @{thm OmegaFix_Operations.Rec_def} @{thm Hoare_BW_fix}
      "P" "Q" A NONE)
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_rec_lv_auto = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name OmegaFix_Operations.Rec}
      @{const_name OmegaFix_Operations.BW_fix} @{thm OmegaFix_Operations.Rec_def} @{thm Hoare_BW_fix_logicv}
      "P" "Q" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_rec_lv_auto_conj' = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name OmegaFix_Operations.Rec}
      @{const_name OmegaFix_Operations.BW_fix} @{thm OmegaFix_Operations.Rec_def} @{thm Hoare_BW_fix_logicv_conj'}
      "P1" "Q1" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"

theorem Hoare_repeat_break:
  fixes body P Q
  assumes H: "\<And>a. Hoare (P a) (body a) (\<lambda>x s. case x of by_continue a \<Rightarrow> P a s | by_break b \<Rightarrow> Q b s)"
  shows "Hoare (P a) (repeat_break body a) Q"
  unfolding repeat_break_def
proof (rule Hoare_Rec)
  fix W a
  assume I: "\<And>a. Hoare (P a) (W a) Q"
  show "Hoare (P a) (repeat_break_f body W a) Q"
    unfolding repeat_break_f_def
  proof (rule Hoare_bind[OF H])
    fix x
    show "Hoare (\<lambda>s. case x of by_continue a \<Rightarrow> P a s | by_break b \<Rightarrow> Q b s)
      (case x of by_continue a' \<Rightarrow> W a' | by_break b \<Rightarrow> MonadErr.ret b) Q"
      by (cases x) (simp_all add: I Hoare_ret)
  qed
qed

theorem Hoare_repeat_break':
  fixes body P Q
  assumes C: "\<And>a. Hoare (P a) (MonadErr.bind (body a) continue_case) P"
    and B: "\<And>a. Hoare (P a) (MonadErr.bind (body a) break_case) Q"
  shows "Hoare (P a) (repeat_break body a) Q"
  by (rule Hoare_repeat_break; rule Hoare_sum[OF C B])

lemma Hoare_repeat_break_noin:
  fixes body P Q
  assumes H: "Hoare P body (\<lambda>x s. case x of by_continue _ \<Rightarrow> P s | by_break b \<Rightarrow> Q b s)"
  shows "Hoare P (repeat_break_noin body) Q"
  unfolding repeat_break_noin_def
proof (rule Hoare_Rec_prog)
  fix W
  assume I: "Hoare P W Q"
  show "Hoare P (repeat_break_f_noinput body W) Q"
    unfolding repeat_break_f_noinput_def
  proof (rule Hoare_bind[OF H])
    fix x
    show "Hoare (\<lambda>s. case x of by_continue _ \<Rightarrow> P s | by_break b \<Rightarrow> Q b s)
      (case x of by_continue _ \<Rightarrow> W | by_break b \<Rightarrow> MonadErr.ret b) Q"
      by (cases x) (simp_all add: I Hoare_ret)
  qed
qed


lemma range_plus_1_aux:
  fixes P :: "int \<Rightarrow> bool" and lo hi
  shows "(\<And>i. lo \<le> i \<and> i < hi \<Longrightarrow> P i) \<Longrightarrow>
    lo+1 \<le> i \<and> i < hi \<Longrightarrow> P i"
  by auto

lemma Hoare_range_iter':
  fixes f :: "int \<Rightarrow> 'a \<Rightarrow> ('s,'a) program"
    and P :: "int \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool" and lo hi :: int
  assumes initial: "lo \<le> hi"
    and body: "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow> Hoare (P i a) (f i a) (P (i+1))"
  shows "Hoare (P lo a) (range_iter lo hi f a) (P hi)"
proof -
  let ?Inv = "\<lambda>(i,a) s. P i a s \<and> (lo \<le> i \<and> i \<le> hi)"
  have invariant: "Hoare (?Inv ia) (function_Rec (range_iter_f hi f) ia) (P hi)" for ia
  proof (rule Hoare_Rec)
    fix W :: "int \<times> 'a \<Rightarrow> ('s,'a) program" and ia :: "int \<times> 'a"
    assume IH: "\<And>ia. Hoare (?Inv ia) (W ia) (P hi)"
    obtain i a where shape: "ia = (i,a)" by (cases ia) auto
    show "Hoare (?Inv ia) (range_iter_f hi f W ia) (P hi)"
      unfolding shape range_iter_f_def split_conv
      apply (rule Hoare_choice)
       apply (rule Hoare_assume_bind)
       apply (rule Hoare_stateless')
       apply (rule Hoare_bind[where Q="P (i+1)"])
        apply (rule body)
        apply auto[1]
       apply (rule Hoare_cons_pre[OF _ IH])
       apply auto[1]
      apply (rule Hoare_assume_bind)
      apply (rule Hoare_ret)
      by auto
  qed
  show ?thesis unfolding range_iter_def
    by (rule Hoare_cons_pre[OF _ invariant[of "(lo,a)"]]) (use initial in auto)
qed

lemma Hoare_range_iter_break':
  fixes f :: "int \<Rightarrow> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program"
    and P :: "int \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool" and Q lo hi
  assumes initial: "lo \<le> hi"
    and body: "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow>
      Hoare (P i a) (f i a) (\<lambda>res s. case res of by_continue a \<Rightarrow> P (i+1) a s | by_break b \<Rightarrow> Q b s)"
  shows "Hoare (P lo a) (range_iter_break lo hi f a)
    (\<lambda>res s. case res of by_continue a \<Rightarrow> P hi a s | by_break b \<Rightarrow> Q b s)"
proof -
  let ?Inv = "\<lambda>(i,a) s. P i a s \<and> (lo \<le> i \<and> i \<le> hi)"
  let ?Post = "\<lambda>res s. case res of by_continue a \<Rightarrow> P hi a s | by_break b \<Rightarrow> Q b s"
  have invariant: "Hoare (?Inv ia) (function_Rec (range_iter_break_f hi f) ia) ?Post" for ia
  proof (rule Hoare_Rec)
    fix W :: "int \<times> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program" and ia :: "int \<times> 'a"
    assume IH: "\<And>ia. Hoare (?Inv ia) (W ia) ?Post"
    obtain i a where shape: "ia = (i,a)" by (cases ia) auto
    show "Hoare (?Inv ia) (range_iter_break_f hi f W ia) ?Post"
      unfolding shape range_iter_break_f_def split_conv
      apply (rule Hoare_choice)
       apply (rule Hoare_assume_bind)
       apply (rule Hoare_stateless')
       apply (rule Hoare_bind[where Q="\<lambda>res s. case res of by_continue a \<Rightarrow> P (i+1) a s | by_break b \<Rightarrow> Q b s"])
        apply (rule body)
        apply auto[1]
       subgoal for res
         apply (cases res)
          apply simp
          apply (rule Hoare_cons_pre[OF _ IH])
          apply auto[1]
         apply (simp add: break_def)
         apply (rule Hoare_ret)
         by simp
      apply (rule Hoare_assume_bind)
      apply (simp add: continue_def)
      apply (rule Hoare_ret)
      by auto
  qed
  show ?thesis unfolding range_iter_break_def
    by (rule Hoare_cons_pre[OF _ invariant[of "(lo,a)"]]) (use initial in auto)
qed

lemma Hoare_range_iter:
  fixes f Q P lo hi a
  assumes "lo \<le> hi" "\<And>s. Q s \<Longrightarrow> P lo a s"
    "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow> Hoare (P i a) (f i a) (P (i+1))"
  shows "Hoare Q (range_iter lo hi f a) (P hi)"
  apply (rule Hoare_cons_pre[where P="P lo a"])
   apply (rule assms(2), assumption)
  apply (rule Hoare_range_iter'[where f=f and P=P and lo=lo and hi=hi])
  using assms(1,3) by auto

lemma Hoare_range_iter_break:
  fixes f P Q1 Q2 lo hi a
  assumes "lo \<le> hi" "\<And>s. Q1 s \<Longrightarrow> P lo a s"
    "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow>
      Hoare (P i a) (f i a) (\<lambda>res s. case res of by_continue a \<Rightarrow> P (i+1) a s | by_break b \<Rightarrow> Q2 b s)"
  shows "Hoare Q1 (range_iter_break lo hi f a)
    (\<lambda>res s. case res of by_continue a \<Rightarrow> P hi a s | by_break b \<Rightarrow> Q2 b s)"
  apply (rule Hoare_cons_pre[where P="P lo a"])
   apply (rule assms(2), assumption)
  apply (rule Hoare_range_iter_break'[where f=f and P=P and Q=Q2 and lo=lo and hi=hi])
  using assms(1,3) by auto

lemma app_singleton_tail: "(prefix @ [a]) @ xs = prefix @ a # xs"
  by simp

lemma Hoare_list_iter_aux:
  fixes P body prefix
  assumes H: "\<And>pfx x b. Hoare (P pfx b) (body x b) (\<lambda>b' s. P (pfx @ [x]) b' s)"
  shows "Hoare (P prefix b) (list_iter body xs b) (\<lambda>b' s. P (prefix @ xs) b' s)"
proof (induction xs arbitrary: prefix b)
  case Nil show ?case by (simp add: Hoare_ret)
next
  case (Cons a xs)
  show ?case
    apply simp
    apply (rule Hoare_bind[OF H])
    using Cons.IH[of "prefix @ [a]"] by simp
qed

theorem Hoare_list_iter:
  fixes P body
  assumes "\<And>prefix x b. Hoare (P prefix b) (body x b) (\<lambda>b' s. P (prefix @ [x]) b' s)"
  shows "Hoare (P [] b) (list_iter body xs b) (P xs)"
  using Hoare_list_iter_aux[OF assms, where prefix="[]"] by simp

lemma range_iter_no_iter:
  fixes f P lo hi
  assumes "hi < lo"
  shows "Hoare (P a) (range_iter lo hi f a) P"
  apply (subst range_iter_unfold[unfolded program_equiv_is_record_equality])
  using assms by (auto simp: Hoare_def choice_def testPure_def MonadErr.bind_def
      MonadErr.nrm_nrm_def MonadErr.nrm_err_def MonadErr.ret_def)

theorem Hoare_forset:
  fixes P :: "('a \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> bool"
    and universe :: "'a \<Rightarrow> bool" and body :: "'a \<Rightarrow> ('s,unit) program"
  assumes proper: "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) P"
    and H: "\<And>done a. done \<le> universe \<Longrightarrow> universe a \<Longrightarrow> \<not> done a \<Longrightarrow>
      Hoare (P done) (body a) (\<lambda>_ s. P (\<lambda>x. done x \<or> x=a) s)"
  shows "Hoare (P (\<lambda>_. False)) (forset universe body) (\<lambda>_ s. P universe s)"
proof -
  let ?Done = "\<lambda>todo x. universe x \<and> \<not> todo x"
  let ?Inv = "\<lambda>todo s. P (?Done todo) s \<and> todo \<le> universe"
  have invariant: "Hoare (?Inv todo) (function_Rec (forset_f body) todo) (\<lambda>_ s. P universe s)" for todo
  proof (rule Hoare_Rec)
    fix W :: "('a \<Rightarrow> bool) \<Rightarrow> ('s,unit) program" and todo :: "'a \<Rightarrow> bool"
    assume IH: "\<And>todo. Hoare (?Inv todo) (W todo) (\<lambda>(_::unit) s. P universe s)"
    have get_rule: "Hoare (?Inv todo) (get (\<lambda>_ a. todo a)) (\<lambda>a s. ?Inv todo s \<and> todo a)"
      by (auto simp: Hoare_def get_def)
    have selected: "Hoare (\<lambda>s. ?Inv todo s \<and> todo a)
      (MonadErr.bind (body a) (\<lambda>_. W (\<lambda>x. todo x \<and> x \<noteq> a))) (\<lambda>_ s. P universe s)" for a
    proof (rule Hoare_stateless')
      assume ta: "todo a"
      show "Hoare (?Inv todo) (MonadErr.bind (body a) (\<lambda>_. W (\<lambda>x. todo x \<and> x \<noteq> a))) (\<lambda>_ s. P universe s)"
      proof (rule Hoare_stateless')
        assume subset: "todo \<le> universe"
        have ds: "?Done todo \<le> universe" by (auto simp: le_fun_def)
        have ua: "universe a" using subset ta by (auto simp: le_fun_def)
        have nd: "\<not> ?Done todo a" using ta by simp
        have bh: "Hoare (P (?Done todo)) (body a) (\<lambda>_ s. P (\<lambda>x. ?Done todo x \<or> x=a) s)"
          by (rule H[OF ds ua nd])
        have eqdone: "(\<lambda>x. ?Done todo x \<or> x=a) = ?Done (\<lambda>x. todo x \<and> x \<noteq> a)"
          using ua by (auto simp: fun_eq_iff)
        show "Hoare (P (?Done todo)) (MonadErr.bind (body a) (\<lambda>_. W (\<lambda>x. todo x \<and> x \<noteq> a))) (\<lambda>_ s. P universe s)"
          apply (rule Hoare_bind[OF bh])
          apply (rule Hoare_cons_pre[OF _ IH])
          using subset by (auto simp: eqdone le_fun_def)
      qed
    qed
    show "Hoare (?Inv todo) (forset_f body W todo) (\<lambda>_ s. P universe s)"
      unfolding forset_f_def
      apply (rule Hoare_choice)
       apply (rule Hoare_bind[OF get_rule selected])
      apply (rule Hoare_assume_bind)
      apply (rule Hoare_ret)
      by simp
  qed
  show ?thesis unfolding forset_def
    by (rule Hoare_cons_pre[OF _ invariant[of universe]]) simp
qed

definition weakestpre :: "('s,'a) program \<Rightarrow> ('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> bool" where
  "weakestpre c Q s = (\<not> MonadErr.err c s \<and> (\<forall>a t. MonadErr.nrm c s a t \<longrightarrow> Q a t))"

definition valid_angelic_triple where
  "valid_angelic_triple P c Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>a t. MonadErr.nrm c s a t \<and> Q a t))"

lemma wp_spec:
  fixes c s1 s2 a Q
  shows "MonadErr.nrm c s1 a s2 \<Longrightarrow> weakestpre c Q s1 \<Longrightarrow> Q a s2"
  by (auto simp: weakestpre_def)

lemma wp_spec_err:
  fixes c s1 Q
  shows "weakestpre c Q s1 \<Longrightarrow> \<not> MonadErr.err c s1"
  by (simp add: weakestpre_def)

lemma wp_self:
  fixes c s
  shows "\<not> MonadErr.err c s \<Longrightarrow> weakestpre c (\<lambda>a s'. MonadErr.nrm c s a s') s"
  by (simp add: weakestpre_def)

lemma wp_Hoare:
  fixes c Q
  shows "Hoare (weakestpre c Q) c Q"
  by (auto simp: Hoare_def weakestpre_def)

lemma wp_Hoare_iff:
  fixes P Q c
  shows "P \<le> weakestpre c Q \<longleftrightarrow> Hoare P c Q"
  by (auto simp: Hoare_def weakestpre_def le_fun_def; blast)

lemma wp_progequiv:
  fixes c1 c2 Q
  shows "ProgramPO.equiv c2 c1 \<Longrightarrow> weakestpre c1 Q = weakestpre c2 Q"
  by (simp add: program_equiv_is_record_equality)

lemma wp_progrefine:
  fixes c1 c2 Q
  shows "MonadErr.nrm c2 \<le> MonadErr.nrm c1 \<Longrightarrow> MonadErr.err c2 \<le> MonadErr.err c1 \<Longrightarrow>
    weakestpre c1 Q \<le> weakestpre c2 Q"
  by (auto simp: weakestpre_def le_fun_def; blast)

lemma wp_conseq:
  fixes c Q1 Q2
  shows "Q1 \<le> Q2 \<Longrightarrow> weakestpre c Q1 \<le> weakestpre c Q2"
  by (auto simp: weakestpre_def le_fun_def)

lemma wp_bind:
  fixes f g Q
  shows "weakestpre (MonadErr.bind f g) Q = weakestpre f (\<lambda>a. weakestpre (g a) Q)"
  by (auto simp: fun_eq_iff weakestpre_def bind_nrm_iff bind_err_iff; blast)

lemma wp_ret:
  fixes a Q
  shows "weakestpre (MonadErr.ret a) Q = Q a"
  by (auto simp: fun_eq_iff weakestpre_def MonadErr.ret_def)

lemma wp_choice:
  fixes c1 c2 Q
  shows "weakestpre (choice c1 c2) Q = (\<lambda>s. weakestpre c1 Q s \<and> weakestpre c2 Q s)"
  by (auto simp: fun_eq_iff weakestpre_def choice_def)

lemma wp_assume_coqprop:
  fixes P Q
  shows "P \<Longrightarrow> weakestpre (testPure P) Q = Q ()"
  by (auto simp: fun_eq_iff weakestpre_def testPure_def)

lemma wp_assume:
  fixes P Q
  shows "weakestpre (test P) Q = (\<lambda>s. P s \<longrightarrow> Q () s)"
  by (auto simp: fun_eq_iff weakestpre_def test_def)

lemma wp_any:
  fixes A Q
  shows "weakestpre (any A) Q = (\<lambda>s. \<forall>a. Q a s)"
  by (auto simp: fun_eq_iff weakestpre_def any_def)

lemma wp_assert:
  fixes P Q
  shows "weakestpre (assert P) Q = (\<lambda>s. P \<and> Q () s)"
  by (auto simp: fun_eq_iff weakestpre_def assert_def)

lemma wp_assertS:
  fixes P Q
  shows "weakestpre (assertS P) Q = (\<lambda>s. P s \<and> Q () s)"
  by (auto simp: fun_eq_iff weakestpre_def assertS_def)

lemma wp_get:
  fixes Pa Q
  shows "weakestpre (get Pa) Q = (\<lambda>s. \<forall>a. Pa s a \<longrightarrow> Q a s)"
  by (auto simp: fun_eq_iff weakestpre_def get_def)

lemma wp_get':
  fixes f Q
  shows "weakestpre (get' f) Q = (\<lambda>s. \<forall>a. a = f s \<longrightarrow> Q a s)"
  by (auto simp: fun_eq_iff weakestpre_def get'_def get_def)

lemma wp_update:
  fixes P Q
  shows "weakestpre (update P) Q = (\<lambda>s. \<forall>s'. P s s' \<longrightarrow> Q () s')"
  by (auto simp: fun_eq_iff weakestpre_def update_def)

lemma wp_update':
  fixes f Q
  shows "weakestpre (update' f) Q = (\<lambda>s. \<forall>s'. s' = f s \<longrightarrow> Q () s')"
  by (auto simp: fun_eq_iff weakestpre_def update'_def update_def)


definition tag_funcspec_left :: "('s,'a,'r,'v) monad_funcspec \<Rightarrow> ('s,'a,'r,'v+'w) monad_funcspec" where
  "tag_funcspec_left fs = mk_mfs (Inl ` mFS_lv fs)
    (\<lambda>a v s. case v of Inl x \<Rightarrow> mFS_pre fs a x s | Inr _ \<Rightarrow> False)
    (\<lambda>a v r s. case v of Inl x \<Rightarrow> mFS_Post fs a x r s | Inr _ \<Rightarrow> False)"

definition tag_funcspec_right :: "('s,'a,'r,'w) monad_funcspec \<Rightarrow> ('s,'a,'r,'v+'w) monad_funcspec" where
  "tag_funcspec_right fs = mk_mfs (Inr ` mFS_lv fs)
    (\<lambda>a v s. case v of Inl _ \<Rightarrow> False | Inr x \<Rightarrow> mFS_pre fs a x s)
    (\<lambda>a v r s. case v of Inl _ \<Rightarrow> False | Inr x \<Rightarrow> mFS_Post fs a x r s)"

lemma tag_funcspec_left_preserves:
  "monad_sat_funcspec m (tag_funcspec_left fs) \<longleftrightarrow> monad_sat_funcspec m fs"
  by (simp add: monad_sat_funcspec_def tag_funcspec_left_def mk_mfs_def)

lemma tag_funcspec_right_preserves:
  "monad_sat_funcspec m (tag_funcspec_right fs) \<longleftrightarrow> monad_sat_funcspec m fs"
  by (simp add: monad_sat_funcspec_def tag_funcspec_right_def mk_mfs_def)

lemma tagged_specification_lists_preserve:
  "list_all (monad_sat_funcspec m)
    (map tag_funcspec_left left @ map tag_funcspec_right right)
    \<longleftrightarrow> list_all (monad_sat_funcspec m) left \<and> list_all (monad_sat_funcspec m) right"
  by (simp add: list_all_iff ball_Un tag_funcspec_left_preserves tag_funcspec_right_preserves)

lemma tagged_specification_empty_fibre:
  "mFS_lv fs = {} \<Longrightarrow> mFS_lv (tag_funcspec_left fs) = {} \<and> mFS_lv (tag_funcspec_right fs) = {}"
  by (simp add: tag_funcspec_left_def tag_funcspec_right_def mk_mfs_def)

lemma tagged_specification_wrong_tags:
  "Inr x \<notin> mFS_lv (tag_funcspec_left fs) \<and> Inl y \<notin> mFS_lv (tag_funcspec_right gs)"
  by (auto simp: tag_funcspec_left_def tag_funcspec_right_def mk_mfs_def)


local_setup \<open>Monad_Methods.register_methods "MonadErr"
  [("hoare_rec", "MonadErrHoare.hoare_rec"),
   ("monad_law", "MonadErrHoare.monad_law"),
   ("hoare_intros", "MonadErrHoare.hoare_intros"),
   ("stateless_intros", "MonadErrHoare.stateless_intros"),
   ("hoare_bind", "MonadErrHoare.hoare_bind"),
   ("hoare_conj", "MonadErrHoare.hoare_conj"),
   ("hoare_bind'", "MonadErrHoare.hoare_bind'"),
   ("hoare_step", "MonadErrHoare.hoare_step"),
   ("hoare_auto", "MonadErrHoare.hoare_auto"),
   ("hoare_auto_s", "MonadErrHoare.hoare_auto_s"),
   ("hoare_cons_pre", "MonadErrHoare.hoare_cons_pre"),
   ("hoare_cons_post", "MonadErrHoare.hoare_cons_post"),
   ("hoare_cons", "MonadErrHoare.hoare_cons"),
   ("hoare_fix_nolv_auto", "MonadErrHoare.hoare_fix_nolv_auto"),
   ("hoare_fix_lv_auto", "MonadErrHoare.hoare_fix_lv_auto"),
   ("hoare_fix_lv_auto_conj", "MonadErrHoare.hoare_fix_lv_auto_conj"),
   ("hoare_fix_lv_auto_conj'", "MonadErrHoare.hoare_fix_lv_auto_conj'"),
   ("hoare_rec_nolv_auto", "MonadErrHoare.hoare_rec_nolv_auto"),
   ("hoare_rec_lv_auto", "MonadErrHoare.hoare_rec_lv_auto"),
   ("hoare_rec_lv_auto_conj'", "MonadErrHoare.hoare_rec_lv_auto_conj'"),
   ("intro_bound", "MonadErrHoare.intro_bound"),
   ("monad_equiv", "MonadErrHoare.monad_equiv"),
   ("hoare_apply", "MonadErrHoare.hoare_apply")]\<close>

unbundle no proper_relation_syntax

end
