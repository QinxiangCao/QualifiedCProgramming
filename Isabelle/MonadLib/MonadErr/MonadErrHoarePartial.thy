theory MonadErrHoarePartial
  imports MonadLib.MonadErrHoare
begin

unbundle proper_relation_syntax

definition Hoare_nrm ::
  "('s \<Rightarrow> bool) \<Rightarrow> ('s,'a) program \<Rightarrow> ('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> bool" where
  "Hoare_nrm P c Q \<longleftrightarrow>
    (\<forall>a s1 s2. P s1 \<longrightarrow> MonadErr.nrm c s1 a s2 \<longrightarrow> Q a s2)"

lemma Hoare_implies_nrm: "Hoare P c Q \<Longrightarrow> Hoare_nrm P c Q"
  unfolding Hoare_def Hoare_nrm_def by blast

lemma Hoare_nrm_skip:
  "(\<And>a. Hoare_nrm (\<lambda>_. True) (f a) Q) \<Longrightarrow>
    Hoare_nrm P (MonadErr.bind c f) Q"
  unfolding Hoare_nrm_def by (auto simp: bind_nrm_iff; blast)

lemma Hoare_nrm_proequiv:
  "ProgramPO.equiv c1 c2 \<Longrightarrow> Hoare_nrm P c1 Q \<Longrightarrow> Hoare_nrm P c2 Q"
  by (simp add: program_equiv_is_record_equality)

lemma Hoare_programequiv_iff_Proper:
  "Proper (ProgramPO.equiv \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) (Hoare_nrm P)"
  unfolding Proper_def respectful_def by (simp add: program_equiv_is_record_equality)

lemma Hoare_nrm_bind:
  "Hoare_nrm P c1 Q \<Longrightarrow> (\<And>a. Hoare_nrm (Q a) (c2 a) R) \<Longrightarrow>
    Hoare_nrm P (MonadErr.bind c1 c2) R"
  unfolding Hoare_nrm_def by (auto simp: bind_nrm_iff; blast)

lemma Hoare_nrm_assert:
  "Q \<Longrightarrow> Hoare_nrm P (assert Q) (\<lambda>_. P)"
  by (auto simp: Hoare_nrm_def assert_def)

lemma Hoare_nrm_assertS:
  "(\<And>s. P s \<Longrightarrow> Q s) \<Longrightarrow> Hoare_nrm P (assertS Q) (\<lambda>_. P)"
  by (auto simp: Hoare_nrm_def assertS_def)

theorem Hoare_nrm_any: "Hoare_nrm P (any A) (\<lambda>_. P)"
  by (auto simp: Hoare_nrm_def any_def)

theorem Hoare_nrm_any_bind:
  "(\<And>a. Hoare_nrm P (f a) Q) \<Longrightarrow>
    Hoare_nrm P (MonadErr.bind (any A) f) Q"
  by (auto simp: Hoare_nrm_def bind_nrm_iff any_def; blast)

theorem Hoare_nrm_get:
  "Hoare_nrm P (get Pa) (\<lambda>a s2. Pa s2 a \<and> P s2)"
  by (auto simp: Hoare_nrm_def get_def)

theorem Hoare_nrm_update:
  "Hoare_nrm P (update Q) (\<lambda>_ s2. \<exists>s1. Q s1 s2 \<and> P s1)"
  by (auto simp: Hoare_nrm_def update_def)

theorem Hoare_nrm_conseq:
  "(\<And>s. P1 s \<Longrightarrow> P2 s) \<Longrightarrow> (\<And>a s. Q2 a s \<Longrightarrow> Q1 a s) \<Longrightarrow>
    Hoare_nrm P2 f Q2 \<Longrightarrow> Hoare_nrm P1 f Q1"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_spec_derivation:
  "(\<And>l. Hoare_nrm (SpecP l) c (SpecQ l)) \<Longrightarrow>
    (\<And>s0 a s1. P s0 \<Longrightarrow> (\<And>l. SpecP l s0 \<Longrightarrow> SpecQ l a s1) \<Longrightarrow> Q a s1) \<Longrightarrow>
    Hoare_nrm P c Q"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_cons_pre:
  "(\<And>s. P' s \<Longrightarrow> P s) \<Longrightarrow> Hoare_nrm P c Q \<Longrightarrow> Hoare_nrm P' c Q"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_cons_post:
  "(\<And>a s. Q a s \<Longrightarrow> Q' a s) \<Longrightarrow> Hoare_nrm P c Q \<Longrightarrow> Hoare_nrm P c Q'"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_choice:
  "Hoare_nrm P c1 Q \<Longrightarrow> Hoare_nrm P c2 Q \<Longrightarrow> Hoare_nrm P (choice c1 c2) Q"
  unfolding Hoare_nrm_def choice_def by auto

lemma Hoare_nrm_ret:
  "(\<And>s. P s \<Longrightarrow> Q a s) \<Longrightarrow> Hoare_nrm P (MonadErr.ret a) Q"
  unfolding Hoare_nrm_def MonadErr.ret_def by auto

lemma Hoare_nrm_post_true: "Hoare_nrm P c (\<lambda>_ _. True)"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_progrefine:
  "(\<And>s a t. MonadErr.nrm c2 s a t \<Longrightarrow> MonadErr.nrm c1 s a t) \<Longrightarrow>
    Hoare_nrm P c1 Q \<Longrightarrow> Hoare_nrm P c2 Q"
  unfolding Hoare_nrm_def by blast

lemma Hoare_BW_fix_nerr:
  assumes step: "\<And>W. (\<And>a. Hoare_nrm (P a) (W a) (Q a)) \<Longrightarrow>
    (\<And>a. Hoare_nrm (P a) (f W a) (Q a))"
  shows "Hoare (\<lambda>s. P a s \<and> \<not> MonadErr.err
    (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) f a) s)
    (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) f a) (Q a)"
proof -
  have finite: "Hoare_nrm (P a) (((f ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q a)" for n a
  proof (induction n arbitrary: a)
    case 0
    show ?case by (simp add: Hoare_nrm_def ProgramPO.bot_def)
  next
    case (Suc n)
    show ?case unfolding funpow.simps comp_apply by (rule step[OF Suc.IH])
  qed
  have "Hoare (\<lambda>s. P a s \<and> \<not> MonadErr.err (function_Rec f a) s) (function_Rec f a) (Q a)"
    using finite unfolding Hoare_nrm_def Hoare_def function_Rec_nrm by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

theorem Hoare_BW_fix_logicv_conj_nerr:
  assumes known: "\<And>a d. Hoare (P2 a d)
      (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F a) (Q2 a d)"
    and step: "\<And>W. (\<And>a d. Hoare_nrm (P2 a d) (W a) (Q2 a d)) \<Longrightarrow>
      (\<And>a c. Hoare_nrm (P1 a c) (W a) (Q1 a c)) \<Longrightarrow>
      (\<And>a d. Hoare_nrm (P2 a d) (F W a) (Q2 a d)) \<Longrightarrow>
      (\<And>a c. Hoare_nrm (P1 a c) (F W a) (Q1 a c))"
  shows "Hoare (\<lambda>s. P1 a c s \<and> \<not> MonadErr.err
      (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F a) s)
    (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F a) (Q1 a c)"
proof -
  have known_finite: "Hoare_nrm (P2 a d) (((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q2 a d)" for n a d
  proof -
    have K: "Hoare (P2 a d) (function_Rec F a) (Q2 a d)"
      unfolding OmegaFix_Operations.Rec_def by (rule known)
    show ?thesis using K unfolding Hoare_def Hoare_nrm_def function_Rec_nrm by blast
  qed
  have finite: "Hoare_nrm (P1 a c) (((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q1 a c)" for n a c
  proof (induction n arbitrary: a c)
    case 0
    show ?case by (simp add: Hoare_nrm_def ProgramPO.bot_def)
  next
    case (Suc n)
    show ?case unfolding funpow.simps comp_apply
    proof (rule step[OF known_finite Suc.IH])
      fix a d
      show "Hoare_nrm (P2 a d) (F ((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q2 a d)"
        using known_finite[where n="Suc n" and a=a and d=d] by simp
    qed
  qed
  have "Hoare (\<lambda>s. P1 a c s \<and> \<not> MonadErr.err (function_Rec F a) s) (function_Rec F a) (Q1 a c)"
    using finite unfolding Hoare_nrm_def Hoare_def function_Rec_nrm by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

theorem Hoare_nrm_disj:
  "Hoare_nrm P1 f Q \<Longrightarrow> Hoare_nrm P2 f Q \<Longrightarrow>
    Hoare_nrm (\<lambda>s. P1 s \<or> P2 s) f Q"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_choice_disj:
  "Hoare_nrm P c1 Q1 \<Longrightarrow> Hoare_nrm P c2 Q2 \<Longrightarrow>
    Hoare_nrm P (choice c1 c2) (\<lambda>a s. Q1 a s \<or> Q2 a s)"
  unfolding Hoare_nrm_def choice_def by auto

lemma Hoare_nrm_assume':
  "Q \<Longrightarrow> Hoare_nrm P (testPure Q) (\<lambda>_ s. P s \<and> Q)"
  unfolding Hoare_nrm_def testPure_def by auto

lemma Hoare_nrm_assume_bind:
  "(P2 \<Longrightarrow> Hoare_nrm P1 c Q) \<Longrightarrow>
    Hoare_nrm P1 (MonadErr.bind (testPure P2) (\<lambda>_. c)) Q"
  by (auto simp: Hoare_nrm_def bind_nrm_iff testPure_def; blast)

lemma Hoare_nrm_assumeS:
  "Hoare_nrm P1 (test P2) (\<lambda>_ s. P1 s \<and> P2 s)"
  by (auto simp: Hoare_nrm_def test_def)

lemma Hoare_nrm_assumeS_bind:
  "Hoare_nrm (\<lambda>s. P1 s \<and> P2 s) c Q \<Longrightarrow>
    Hoare_nrm P1 (MonadErr.bind (test P2) (\<lambda>_. c)) Q"
  by (auto simp: Hoare_nrm_def bind_nrm_iff test_def; blast)

lemma Hoare_nrm_assert_bind:
  "(P' \<Longrightarrow> Hoare_nrm P c Q) \<Longrightarrow>
    Hoare_nrm P (MonadErr.bind (assert P') (\<lambda>_. c)) Q"
  by (auto simp: Hoare_nrm_def bind_nrm_iff assert_def; blast)

lemma Hoare_nrm_assertS_bind_intro:
  "Hoare_nrm P c Q \<Longrightarrow> Hoare_nrm P (MonadErr.bind (assertS P') (\<lambda>_. c)) Q"
  by (auto simp: Hoare_nrm_def bind_nrm_iff assertS_def; blast)

lemma Hoare_nrm_assertS_bind:
  "(\<And>s. P s \<Longrightarrow> Q s) \<Longrightarrow>
    Hoare_nrm P (MonadErr.bind (assertS Q) (\<lambda>_. c)) R \<longleftrightarrow> Hoare_nrm P c R"
  by (auto simp: Hoare_nrm_def bind_nrm_iff assertS_def; blast)

lemma Hoare_nrm_step:
  "Hoare_nrm P f (\<lambda>a s2. \<exists>s1. MonadErr.nrm f s1 a s2 \<and> P s1)"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_state_intro:
  "(\<And>s0. P s0 \<Longrightarrow> Hoare_nrm (\<lambda>s. s = s0) c Q) \<Longrightarrow> Hoare_nrm P c Q"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_conj:
  "Hoare_nrm P c Q \<Longrightarrow> Hoare_nrm P c R \<Longrightarrow>
    Hoare_nrm P c (\<lambda>a s. Q a s \<and> R a s)"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_Hoare_conj:
  "Hoare_nrm P c Q \<Longrightarrow> Hoare P c R \<Longrightarrow> Hoare P c (\<lambda>a s. Q a s \<and> R a s)"
  unfolding Hoare_nrm_def Hoare_def by blast

lemma Hoare_nrm_pre_ex:
  "(\<And>x. Hoare_nrm (P x) f Q) \<Longrightarrow> Hoare_nrm (\<lambda>s. \<exists>x. P x s) f Q"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_stateless:
  "(P \<Longrightarrow> Hoare_nrm (\<lambda>_. True) c Q) \<Longrightarrow> Hoare_nrm (\<lambda>_. P) c Q"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_stateless':
  "(P \<Longrightarrow> Hoare_nrm P' c Q) \<Longrightarrow> Hoare_nrm (\<lambda>s. P' s \<and> P) c Q"
  unfolding Hoare_nrm_def by blast

lemma Hoare_nrm_bot: "Hoare_nrm P ProgramPO.bot Q"
  by (simp add: Hoare_nrm_def ProgramPO.bot_def)

lemma Hoare_nrm_update_bind:
  "(\<And>s1. P s1 \<Longrightarrow> Hoare_nrm (\<lambda>s2. f s1 s2) c Q) \<Longrightarrow>
    Hoare_nrm P (MonadErr.bind (update f) (\<lambda>_. c)) Q"
  by (auto simp: Hoare_nrm_def bind_nrm_iff update_def; blast)

lemma Hoare_nrm_update_s:
  "Hoare_nrm (\<lambda>s. s = s0) (update f) (\<lambda>_ s1. f s0 s1)"
  by (auto simp: Hoare_nrm_def update_def)

lemma Hoare_nrm_update':
  "Hoare_nrm (\<lambda>s. s = s0) (update' f) (\<lambda>_ s1. s1 = f s0)"
  by (auto simp: Hoare_nrm_def update'_def update_def)

lemma Hoare_nrm_get_s:
  "Hoare_nrm (\<lambda>s. s = s0) (get Pa) (\<lambda>a s1. s1 = s0 \<and> Pa s0 a)"
  by (auto simp: Hoare_nrm_def get_def)

lemma Hoare_nrm_get':
  "Hoare_nrm (\<lambda>s. s = s0) (get' fa) (\<lambda>a s1. s1 = s0 \<and> a = fa s0)"
  by (auto simp: Hoare_nrm_def get'_def get_def)

lemma Hoare_nrm_BW_fix:
  assumes step: "\<And>W. (\<And>a. Hoare_nrm (P a) (W a) (Q a)) \<Longrightarrow>
    (\<And>a. Hoare_nrm (P a) (f W a) (Q a))"
  shows "Hoare_nrm (P a) (OmegaFix_Operations.BW_fix
    (function_olub oLub_program) (function_bot bot_program) f a) (Q a)"
proof -
  have finite: "Hoare_nrm (P a) (((f ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q a)" for n a
  proof (induction n arbitrary: a)
    case 0 show ?case by (simp add: Hoare_nrm_bot)
  next
    case (Suc n) show ?case unfolding funpow.simps comp_apply by (rule step[OF Suc.IH])
  qed
  have "Hoare_nrm (P a) (function_Rec f a) (Q a)"
    using finite unfolding Hoare_nrm_def function_Rec_nrm by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

lemma Hoare_nrm_BW_fix_logicv:
  assumes step: "\<And>W. (\<And>a c. Hoare_nrm (P a c) (W a) (Q a c)) \<Longrightarrow>
    (\<And>a c. Hoare_nrm (P a c) (f W a) (Q a c))"
  shows "Hoare_nrm (P a c) (OmegaFix_Operations.BW_fix
    (function_olub oLub_program) (function_bot bot_program) f a) (Q a c)"
proof -
  have finite: "Hoare_nrm (P a c) (((f ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q a c)" for n a c
  proof (induction n arbitrary: a c)
    case 0 show ?case by (simp add: Hoare_nrm_bot)
  next
    case (Suc n) show ?case unfolding funpow.simps comp_apply by (rule step[OF Suc.IH])
  qed
  have "Hoare_nrm (P a c) (function_Rec f a) (Q a c)"
    using finite unfolding Hoare_nrm_def function_Rec_nrm by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

lemma Hoare_nrm_BW_fix_prog:
  assumes step: "\<And>W. Hoare_nrm P W Q \<Longrightarrow> Hoare_nrm P (f W) Q"
  shows "Hoare_nrm P (OmegaFix_Operations.BW_fix oLub_program bot_program f) Q"
proof -
  have finite: "Hoare_nrm P ((f ^^ n) ProgramPO.bot) Q" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_nrm_bot)
  next
    case (Suc n) show ?case unfolding funpow.simps comp_apply by (rule step[OF Suc.IH])
  qed
  have "Hoare_nrm P (program_Rec f) Q"
    using finite unfolding Hoare_nrm_def program_Rec_nrm by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

theorem Hoare_nrm_BW_fix_logicv_conj:
  assumes known: "\<And>a d. Hoare_nrm (P2 a d)
      (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F a) (Q2 a d)"
    and step: "\<And>W. (\<And>a d. Hoare_nrm (P2 a d) (W a) (Q2 a d)) \<Longrightarrow>
      (\<And>a c. Hoare_nrm (P1 a c) (W a) (Q1 a c)) \<Longrightarrow>
      (\<And>a c. Hoare_nrm (P1 a c) (F W a) (Q1 a c))"
  shows "Hoare_nrm (P1 a c)
    (OmegaFix_Operations.BW_fix (function_olub oLub_program) (function_bot bot_program) F a) (Q1 a c)"
proof -
  have known_finite: "Hoare_nrm (P2 a d) (((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q2 a d)" for n a d
  proof -
    have K: "Hoare_nrm (P2 a d) (function_Rec F a) (Q2 a d)"
      unfolding OmegaFix_Operations.Rec_def by (rule known)
    show ?thesis using K unfolding Hoare_nrm_def function_Rec_nrm by blast
  qed
  have finite: "Hoare_nrm (P1 a c) (((F ^^ n) (\<lambda>_. ProgramPO.bot)) a) (Q1 a c)" for n a c
  proof (induction n arbitrary: a c)
    case 0 show ?case by (simp add: Hoare_nrm_bot)
  next
    case (Suc n) show ?case unfolding funpow.simps comp_apply by (rule step[OF known_finite Suc.IH])
  qed
  have "Hoare_nrm (P1 a c) (function_Rec F a) (Q1 a c)"
    using finite unfolding Hoare_nrm_def function_Rec_nrm by blast
  then show ?thesis unfolding OmegaFix_Operations.Rec_def .
qed

lemma Hoare_nrm_cnt_cnt:
  "(\<And>s. P s \<Longrightarrow> Q a s) \<Longrightarrow> Hoare_nrm P (continue_case (by_continue a)) Q"
  by (simp add: continue_case_def Hoare_nrm_ret)

lemma Hoare_nrm_brk_brk:
  "(\<And>s. P s \<Longrightarrow> Q b s) \<Longrightarrow> Hoare_nrm P (break_case (by_break b)) Q"
  by (simp add: break_case_def Hoare_nrm_ret)

lemma Hoare_nrm_brk_cnt: "Hoare_nrm P (break_case (by_continue a)) Q"
  by (simp add: break_case_def Hoare_nrm_bot)

lemma Hoare_nrm_cnt_brk: "Hoare_nrm P (continue_case (by_break b)) Q"
  by (simp add: continue_case_def Hoare_nrm_bot)

lemma Hoare_nrm_sum:
  assumes C: "Hoare_nrm P (MonadErr.bind c continue_case) Q"
    and B: "Hoare_nrm P (MonadErr.bind c break_case) R"
  shows "Hoare_nrm P c (\<lambda>x s. case x of by_continue a \<Rightarrow> Q a s | by_break b \<Rightarrow> R b s)"
proof -
  have normal: "(case x of by_continue a \<Rightarrow> Q a en | by_break b \<Rightarrow> R b en)"
    if pre: "P st" and run: "MonadErr.nrm c st x en" for st x en
  proof (cases x)
    case (by_continue a)
    have cb: "MonadErr.nrm (MonadErr.bind c continue_case) st a en"
      using run[unfolded by_continue]
      by (auto simp: bind_nrm_iff continue_case_def MonadErr.ret_def
        intro!: exI[where x="by_continue a"] exI[where x=en])
    have "Q a en" using C pre cb unfolding Hoare_nrm_def by blast
    then show ?thesis by (simp add: by_continue)
  next
    case (by_break b)
    have cb: "MonadErr.nrm (MonadErr.bind c break_case) st b en"
      using run[unfolded by_break]
      by (auto simp: bind_nrm_iff break_case_def MonadErr.ret_def
        intro!: exI[where x="by_break b"] exI[where x=en])
    have "R b en" using B pre cb unfolding Hoare_nrm_def by blast
    then show ?thesis by (simp add: by_break)
  qed
  show ?thesis using normal unfolding Hoare_nrm_def by blast
qed

lemma Hoare_nrm_repeat_break:
  assumes body: "\<And>a. Hoare_nrm (P a) (f a)
    (\<lambda>x s. case x of by_continue a \<Rightarrow> P a s | by_break b \<Rightarrow> Q b s)"
  shows "Hoare_nrm (P a) (repeat_break f a) Q"
  unfolding repeat_break_def OmegaFix_Operations.Rec_def
  apply (rule Hoare_nrm_BW_fix[where P=P and Q="\<lambda>_. Q"])
  subgoal for W a
    unfolding repeat_break_f_def
    apply (rule Hoare_nrm_bind[OF body])
    subgoal for x by (cases x) (auto intro: Hoare_nrm_ret)
    done
  done

lemma Hoare_nrm_repeat_break':
  "(\<And>a. Hoare_nrm (P a) (MonadErr.bind (body a) continue_case) P) \<Longrightarrow>
    (\<And>a. Hoare_nrm (P a) (MonadErr.bind (body a) break_case) Q) \<Longrightarrow>
    Hoare_nrm (P a) (repeat_break body a) Q"
  by (rule Hoare_nrm_repeat_break; rule Hoare_nrm_sum)

lemma Hoare_nrm_repeat_break_noin:
  assumes body: "Hoare_nrm P body (\<lambda>x s. case x of by_continue _ \<Rightarrow> P s | by_break b \<Rightarrow> Q b s)"
  shows "Hoare_nrm P (repeat_break_noin body) Q"
  unfolding repeat_break_noin_def OmegaFix_Operations.Rec_def
  apply (rule Hoare_nrm_BW_fix_prog)
  subgoal for W
    unfolding repeat_break_f_noinput_def
    apply (rule Hoare_nrm_bind[OF body])
    subgoal for x by (cases x) (auto intro: Hoare_nrm_ret)
    done
  done

lemma Hoare_nrm_repeat_break_noin':
  "Hoare_nrm P (MonadErr.bind body continue_case) (\<lambda>_. P) \<Longrightarrow>
    Hoare_nrm P (MonadErr.bind body break_case) Q \<Longrightarrow>
    Hoare_nrm P (repeat_break_noin body) Q"
  by (rule Hoare_nrm_repeat_break_noin; rule Hoare_nrm_sum)

theorem Hoare_nrm_whileP:
  fixes cond :: "'s \<Rightarrow> bool" and body :: "('s,unit) program" and P
  assumes body: "Hoare_nrm (\<lambda>s. P s \<and> cond s) body (\<lambda>_. P)"
  shows "Hoare_nrm P (whileP cond body) (\<lambda>_ s. P s \<and> \<not> cond s)"
  unfolding whileP_def OmegaFix_Operations.Rec_def
proof (rule Hoare_nrm_BW_fix_prog)
  fix W :: "('s,unit) program"
  assume W: "Hoare_nrm P W (\<lambda>_ s. P s \<and> \<not> cond s)"
  show "Hoare_nrm P (whileP_f cond body W) (\<lambda>_ s. P s \<and> \<not> cond s)"
    unfolding whileP_f_def
  proof (rule Hoare_nrm_choice)
    show "Hoare_nrm P (MonadErr.bind (test cond) (\<lambda>_. MonadErr.bind body (\<lambda>_. W))) (\<lambda>_ s. P s \<and> \<not> cond s)"
      apply (rule Hoare_nrm_assumeS_bind)
      apply (rule Hoare_nrm_bind[where Q="\<lambda>_. P"])
       apply (rule Hoare_nrm_cons_pre[OF _ body])
       apply blast
      apply (rule W)
      done
    show "Hoare_nrm P (MonadErr.bind (test (\<lambda>s. \<not> cond s)) (\<lambda>_. MonadErr.ret ())) (\<lambda>_ s. P s \<and> \<not> cond s)"
      by (rule Hoare_nrm_assumeS_bind; rule Hoare_nrm_ret)
  qed
qed

lemma Hoare_nrm_while:
  fixes cond :: "('s,bool) program" and body :: "('s,unit) program" and P
  assumes cond: "Hoare_nrm P cond (\<lambda>_. P)" and body: "Hoare_nrm P body (\<lambda>_. P)"
  shows "Hoare_nrm P (while cond body) (\<lambda>_. P)"
  unfolding while_def OmegaFix_Operations.Rec_def
proof (rule Hoare_nrm_BW_fix_prog)
  fix W :: "('s,unit) program"
  assume W: "Hoare_nrm P W (\<lambda>_. P)"
  show "Hoare_nrm P (while_f cond body W) (\<lambda>_. P)"
    unfolding while_f_def
    apply (rule Hoare_nrm_bind[OF cond])
    subgoal for b
      by (cases b; simp only: if_True if_False;
          (rule Hoare_nrm_bind[OF body W] | rule Hoare_nrm_ret))
    done
qed

lemma Hoare_nrm_whileret:
  fixes cond :: "'a \<Rightarrow> ('s,bool) program" and body :: "'a \<Rightarrow> ('s,'a) program" and P a
  assumes cond: "\<And>a. Hoare_nrm (P a) (cond a) (\<lambda>_. P a)"
    and body: "\<And>a. Hoare_nrm (P a) (body a) P"
  shows "Hoare_nrm (P a) (whileret cond body a) P"
  unfolding whileret_def OmegaFix_Operations.Rec_def
proof (rule Hoare_nrm_BW_fix[where P=P and Q="\<lambda>_. P"])
  fix W :: "'a \<Rightarrow> ('s,'a) program" and a
  assume W: "\<And>a. Hoare_nrm (P a) (W a) P"
  show "Hoare_nrm (P a) (whileret_f cond body W a) P"
    unfolding whileret_f_def
    apply (rule Hoare_nrm_bind[OF cond])
    subgoal for b
      by (cases b; simp only: if_True if_False;
          (rule Hoare_nrm_bind[OF body W] | rule Hoare_nrm_ret))
    done
qed

lemma Hoare_nrm_whileretP:
  fixes cond :: "'a \<Rightarrow> 's \<Rightarrow> bool" and body :: "'a \<Rightarrow> ('s,'a) program" and P a
  assumes body: "\<And>a. Hoare_nrm (\<lambda>s. cond a s \<and> P a s) (body a) P"
  shows "Hoare_nrm (P a) (whileretP cond body a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
  unfolding whileretP_def OmegaFix_Operations.Rec_def
proof (rule Hoare_nrm_BW_fix[where P=P and Q="\<lambda>_ a s. P a s \<and> \<not> cond a s"])
  fix W :: "'a \<Rightarrow> ('s,'a) program" and a
  assume W: "\<And>a. Hoare_nrm (P a) (W a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
  show "Hoare_nrm (P a) (whileretP_f cond body W a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
    unfolding whileretP_f_def
    apply (rule Hoare_nrm_choice)
     apply (rule Hoare_nrm_assumeS_bind)
     apply (rule Hoare_nrm_bind[where Q=P])
      apply (rule Hoare_nrm_cons_pre[OF _ body])
      apply blast
     apply (rule W)
    apply (rule Hoare_nrm_assumeS_bind)
    apply (rule Hoare_nrm_ret)
    apply assumption
    done
qed

lemmas source_nrm_dictionary_bind = Hoare_nrm_bind[folded dictionary_bind_evaluation]

method_setup hoare_nrm_bind = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (fn i => FIRST [resolve_tac ctxt [@{thm Hoare_nrm_bind}] i,
      resolve_tac ctxt [@{thm source_nrm_dictionary_bind}] i] THEN resolve_tac ctxt [first] i))
\<close> "Apply the supplied normal-return specification to the first bind component"

method_setup hoare_nrm_bind' = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (SELECT_GOAL (FIRST [resolve_tac ctxt [@{thm Hoare_nrm_bind}] 1,
      resolve_tac ctxt [@{thm source_nrm_dictionary_bind}] 1] THEN resolve_tac ctxt [first] 1 THEN
      ALLGOALS (simp_tac (put_simpset HOL_basic_ss ctxt addsimps @{thms unit_all_eq1 unit_all_eq2})))))
\<close> "Unit-continuation normal-return bind rule"

method_setup hoare_nrm_conj = \<open>
  Scan.succeed (fn ctxt =>
    let fun split i = SUBGOAL (fn (goal,j) =>
      let
        val (head,args) = strip_comb (HOLogic.dest_Trueprop (Logic.strip_assums_concl goal));
        val _ = if fst (dest_Const head) = @{const_name Hoare_nrm} andalso length args=3
          then () else raise Match;
        val (post,_) = strip_comb (Term.strip_abs_body (List.last args));
        val conjunction = (case post of Const (name,_) => name = @{const_name HOL.conj} | _ => false);
      in if conjunction then
          (resolve_tac ctxt [@{thm Hoare_nrm_conj}] THEN_ALL_NEW split) j
         else resolve_tac ctxt [@{thm Hoare_nrm_cons_pre}] j end
      handle Match => no_tac | TERM _ => no_tac) i
    in Method.SIMPLE_METHOD' split end)
\<close> "Split normal-return conjunctions recursively and retain each atomic consequence obligation"

method hoare_nrm_intros = (rule Hoare_nrm_pre_ex)
method stateless_nrm_intros =
  ((rule Hoare_nrm_stateless | rule Hoare_nrm_stateless')?, (intro allI impI)?)

method_setup source_nrm_unfold = \<open>
  Scan.succeed (Monad_Methods.goal_method (K
    @{thms source_hoare_macros dictionary_bind_evaluation dictionary_ret_evaluation}))
\<close> "Expand source macros and dictionary projections, retaining unmatched goals"
method_setup source_nrm_assoc = \<open>
  Scan.succeed (fn ctxt => Method.SIMPLE_METHOD' (fn i => CHANGED
    (CONVERSION (Conv.params_conv ~1 (fn context => Conv.concl_conv ~1
      (Monad_Methods.ordered_instance_conv
        @{thms bind_assoc[unfolded program_equiv_is_record_equality]} context)) ctxt) i)))
\<close> "Rewrite one associativity instance without unfolding recursive programs"
method_setup source_nrm_choice_bind = \<open>
  Scan.succeed (fn ctxt => Method.SIMPLE_METHOD' (fn i => CHANGED
    (CONVERSION (Conv.params_conv ~1 (fn context => Conv.concl_conv ~1
      (Monad_Methods.ordered_instance_conv
        @{thms bind_choice_equiv[unfolded program_equiv_is_record_equality]} context)) ctxt) i)))
\<close> "Distribute one bind over a choice"
method_setup source_nrm_return_bind = \<open>
  Scan.succeed (fn ctxt => Method.SIMPLE_METHOD' (fn i => CHANGED
    (CONVERSION (Conv.params_conv ~1 (fn context => Conv.concl_conv ~1
      (Monad_Methods.ordered_instance_conv
        @{thms bind_ret_l[unfolded program_equiv_is_record_equality]} context)) ctxt) i)))
\<close> "Rewrite one left-unit instance"
method_setup source_nrm_cases = \<open>
  Scan.succeed (Monad_Methods.program_cases_method @{const_name Hoare_nrm})
\<close> "Split exactly the normal-return program's head match"

method hoare_nrm_step =
  (source_nrm_unfold,
   ((match conclusion in "Hoare_nrm _ (MonadErr.bind (MonadErr.bind _ _) _) _" \<Rightarrow>
      \<open>source_nrm_assoc, (hoare_nrm_step?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (choice _ _) _) _" \<Rightarrow>
      \<open>source_nrm_choice_bind, (hoare_nrm_step?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (MonadErr.ret _) _) _" \<Rightarrow>
      \<open>source_nrm_return_bind\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (testPure _) _) _" \<Rightarrow> \<open>rule Hoare_nrm_assume_bind\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (test _) _) _" \<Rightarrow> \<open>rule Hoare_nrm_assumeS_bind\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (assert _) _) _" \<Rightarrow> \<open>rule Hoare_nrm_assert_bind\<close>)
   | (match conclusion in "Hoare_nrm _ (choice _ _) _" \<Rightarrow> \<open>rule Hoare_nrm_choice\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.ret _) _" \<Rightarrow> \<open>rule Hoare_nrm_ret\<close>)
   | (match conclusion in "Hoare_nrm _ (continue_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_nrm_cnt_cnt\<close>)
   | (match conclusion in "Hoare_nrm _ (continue_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_nrm_cnt_brk\<close>)
   | (match conclusion in "Hoare_nrm _ (break_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_nrm_brk_cnt\<close>)
   | (match conclusion in "Hoare_nrm _ (break_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_nrm_brk_brk\<close>)
   | (source_nrm_cases; hoare_nrm_step)); Monad.source_auto)

method hoare_nrm_auto =
  (source_nrm_unfold,
   ((match conclusion in "Hoare_nrm _ (MonadErr.bind (MonadErr.bind _ _) _) _" \<Rightarrow>
      \<open>source_nrm_assoc, (hoare_nrm_auto?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (choice _ _) _) _" \<Rightarrow>
      \<open>source_nrm_choice_bind, (hoare_nrm_auto?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (MonadErr.ret _) _) _" \<Rightarrow>
      \<open>source_nrm_return_bind; (hoare_nrm_auto?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (assert _) _) _" \<Rightarrow>
      \<open>hoare_nrm_bind' Hoare_nrm_assert; (hoare_nrm_auto?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (assertS _) _) _" \<Rightarrow>
      \<open>hoare_nrm_bind' Hoare_nrm_assertS; (hoare_nrm_auto?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (testPure _) _) _" \<Rightarrow>
      \<open>rule Hoare_nrm_assume_bind; (hoare_nrm_auto?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind (test _) _) _" \<Rightarrow>
      \<open>rule Hoare_nrm_assumeS_bind; (hoare_nrm_auto?)\<close>)
   | (match conclusion in "Hoare_nrm _ (choice _ _) _" \<Rightarrow> \<open>rule Hoare_nrm_choice; (hoare_nrm_auto?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.bind _ _) _" \<Rightarrow> \<open>rule Hoare_nrm_bind; (hoare_nrm_auto?)\<close>)
   | (match conclusion in "Hoare_nrm _ (MonadErr.ret _) _" \<Rightarrow> \<open>rule Hoare_nrm_ret\<close>)
   | (match conclusion in "Hoare_nrm _ (continue_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_nrm_cnt_cnt\<close>)
   | (match conclusion in "Hoare_nrm _ (continue_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_nrm_cnt_brk\<close>)
   | (match conclusion in "Hoare_nrm _ (break_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_nrm_brk_cnt\<close>)
   | (match conclusion in "Hoare_nrm _ (break_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_nrm_brk_brk\<close>)
   | (source_nrm_cases; (hoare_nrm_auto?))); Monad.source_auto)

method hoare_nrm_auto_s = hoare_nrm_auto

method_setup source_nrm_equivalence_nf = \<open>
  Scan.succeed (Monad_Methods.goal_method (K
    @{thms continue_case_def break_case_def dictionary_bind_evaluation dictionary_ret_evaluation
      bind_assoc[unfolded program_equiv_is_record_equality]
      bind_choice_equiv[unfolded program_equiv_is_record_equality]
      bind_ret_l[unfolded program_equiv_is_record_equality]
      bind_ret_r[unfolded program_equiv_is_record_equality]}))
\<close> "Normalize the source raw error-program equations without changing the equivalence relation"

method monad_nrm_equiv =
  (source_nrm_equivalence_nf,
   ((solves \<open>simp only: program_equiv_is_record_equality\<close>)
    | (match conclusion in "ProgramPO.equiv (MonadErr.bind _ _) (MonadErr.bind _ _)" \<Rightarrow>
        \<open>rule MonadErrBasic.bind_equiv; (monad_nrm_equiv?)\<close>)
    | MonadErrHoare.monad_equiv))

method_setup hoare_nrm_apply = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (SELECT_GOAL (resolve_tac ctxt [@{thm Hoare_nrm_proequiv}] 1 THEN resolve_tac ctxt [first] 2 THEN
      ALLGOALS (fn i => SELECT_GOAL (NO_CONTEXT_TACTIC ctxt
        (Method.method_cmd ctxt (Token.make_src (@{method monad_nrm_equiv}, Position.none) []) ctxt [])) i))))
\<close> "Apply a supplied normal-return rule after program equivalence"

method_setup hoare_nrm_cons_pre = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method (SOME @{thm Hoare_nrm_cons_pre}) NONE first)
\<close> "Normal-return precondition consequence"
method_setup hoare_nrm_cons_post = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method NONE (SOME @{thm Hoare_nrm_cons_post}) first)
\<close> "Normal-return postcondition consequence"
method_setup hoare_nrm_cons = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method
    (SOME @{thm Hoare_nrm_cons_pre}) (SOME @{thm Hoare_nrm_cons_post}) first)
\<close> "Normal-return precondition and postcondition consequence"

end
