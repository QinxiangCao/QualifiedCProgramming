theory StateRelHoare
  imports "./StateRelBasic" "./FixpointLib"
begin

unbundle proper_relation_syntax


definition Hoare :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,'a) program \<Rightarrow> ('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> bool" where
  "Hoare P c Q \<longleftrightarrow> (\<forall>s1 a s2. P s1 \<longrightarrow> c s1 a s2 \<longrightarrow> Q a s2)"

theorem Hoare_bind:
  fixes P f Q g R
  shows "Hoare P f Q \<Longrightarrow> (\<And>a. Hoare (Q a) (g a) R) \<Longrightarrow> Hoare P (StateRelMonad.bind f g) R"
  unfolding Hoare_def StateRelMonad.bind_def by blast

theorem Hoare_ret:
  fixes P a0
  shows "Hoare (P a0) (StateRelMonad.ret a0) P"
  unfolding Hoare_def StateRelMonad.ret_def by blast

theorem Hoare_step:
  fixes P f
  shows "Hoare P f (\<lambda>a s2. \<exists>s1. f s1 a s2 \<and> P s1)"
  unfolding Hoare_def  by blast

theorem Hoare_choice:
  fixes P f g Q
  shows "Hoare P f Q \<Longrightarrow> Hoare P g Q \<Longrightarrow> Hoare P (choice f g) Q"
  unfolding Hoare_def choice_def by blast

theorem Hoare_choice_disj:
  fixes P f g Q1 Q2
  shows "Hoare P f Q1 \<Longrightarrow> Hoare P g Q2 \<Longrightarrow> Hoare P (choice f g) (\<lambda>a s. Q1 a s \<or> Q2 a s)"
  unfolding Hoare_def choice_def by blast

theorem Hoare_assume_bind:
  fixes P Q f R
  shows "Hoare (\<lambda>s. Q s \<and> P s) f R \<Longrightarrow> Hoare P (StateRelMonad.bind (test Q) (\<lambda>_. f)) R"
  unfolding Hoare_def StateRelMonad.bind_def test_def by blast

theorem Hoare_assume:
  fixes P Q
  shows "Hoare P (test Q) (\<lambda>_ s. P s \<and> Q s)"
  unfolding Hoare_def test_def by blast

theorem Hoare_assume':
  fixes P Q
  shows "Hoare P (test' Q) (\<lambda>_ s. P s \<and> Q)"
  unfolding Hoare_def test'_def by blast

theorem Hoare_assume_bind':
  fixes P Q f R
  shows "(Q \<Longrightarrow> Hoare P f R) \<Longrightarrow> Hoare P (StateRelMonad.bind (test' Q) (\<lambda>_. f)) R"
  unfolding Hoare_def StateRelMonad.bind_def test'_def by blast

theorem Hoare_any:
  fixes P
  shows "Hoare P (any A) (\<lambda>_. P)"
  unfolding Hoare_def any_def by blast

theorem Hoare_any_bind:
  fixes P f Q
  shows "(\<And>a. Hoare P (f a) Q) \<Longrightarrow> Hoare P (StateRelMonad.bind (any A) f) Q"
  unfolding Hoare_def StateRelMonad.bind_def any_def by blast

theorem Hoare_get:
  fixes P Pa
  shows "Hoare P (get Pa) (\<lambda>a s2. Pa s2 a \<and> P s2)"
  unfolding Hoare_def get_def by blast

theorem Hoare_update:
  fixes P Q
  shows "Hoare P (update Q) (\<lambda>a s2. \<exists>s1. Q s1 s2 \<and> P s1)"
  unfolding Hoare_def update_def by blast

theorem Hoare_conseq:
  fixes P1 P2 f Q1 Q2
  shows "(\<And>s. P1 s \<Longrightarrow> P2 s) \<Longrightarrow> (\<And>b s. Q2 b s \<Longrightarrow> Q1 b s) \<Longrightarrow> Hoare P2 f Q2 \<Longrightarrow> Hoare P1 f Q1"
  unfolding Hoare_def  by blast

theorem Hoare_conseq_pre:
  fixes P1 P2 f Q
  shows "(\<And>s. P1 s \<Longrightarrow> P2 s) \<Longrightarrow> Hoare P2 f Q \<Longrightarrow> Hoare P1 f Q"
  unfolding Hoare_def  by blast

theorem Hoare_conseq_post:
  fixes P f Q1 Q2
  shows "(\<And>b s. Q2 b s \<Longrightarrow> Q1 b s) \<Longrightarrow> Hoare P f Q2 \<Longrightarrow> Hoare P f Q1"
  unfolding Hoare_def  by blast

theorem Hoare_conj:
  fixes P f Q1 Q2
  shows "Hoare P f Q1 \<Longrightarrow> Hoare P f Q2 \<Longrightarrow> Hoare P f (\<lambda>a s. Q1 a s \<and> Q2 a s)"
  unfolding Hoare_def  by blast

theorem Hoare_conj':
  fixes P1 P2 f Q
  shows "Hoare P1 f Q \<Longrightarrow> Hoare P2 f Q \<Longrightarrow> Hoare (\<lambda>s. P1 s \<and> P2 s) f Q"
  unfolding Hoare_def  by blast

theorem Hoare_disj:
  fixes P1 P2 f Q
  shows "Hoare P1 f Q \<Longrightarrow> Hoare P2 f Q \<Longrightarrow> Hoare (\<lambda>s. P1 s \<or> P2 s) f Q"
  unfolding Hoare_def  by blast

theorem Hoare_disj_l:
  fixes P f Q1 Q2
  shows "Hoare P f Q1 \<Longrightarrow> Hoare P f (\<lambda>a s. Q1 a s \<or> Q2 a s)"
  unfolding Hoare_def  by blast

theorem Hoare_disj_r:
  fixes P f Q1 Q2
  shows "Hoare P f Q2 \<Longrightarrow> Hoare P f (\<lambda>a s. Q1 a s \<or> Q2 a s)"
  unfolding Hoare_def  by blast

theorem Hoare_forall:
  fixes P f Q
  shows "(\<And>x. Hoare P f (Q x)) \<Longrightarrow> Hoare P f (\<lambda>a s. \<forall>x. Q x a s)"
  unfolding Hoare_def  by blast

theorem Hoare_pre_ex:
  fixes P f Q
  shows "(\<And>x. Hoare (P x) f Q) \<Longrightarrow> Hoare (\<lambda>s. \<exists>x. P x s) f Q"
  unfolding Hoare_def  by blast

theorem hoare_bind_forall:
  fixes P f Q
  shows "(\<forall>x. Hoare P f (Q x)) \<longleftrightarrow> Hoare P f (\<lambda>r s. \<forall>x. Q x r s)"
  unfolding Hoare_def  by blast

theorem Hoare_ret':
  fixes P Q a0
  shows "(\<And>s. P s \<Longrightarrow> Q a0 s) \<Longrightarrow> Hoare P (StateRelMonad.ret a0) Q"
  unfolding Hoare_def StateRelMonad.ret_def by blast

definition continue_case :: "('a,'b) CntOrBrk \<Rightarrow> ('s,'a) program" where
  "continue_case x = (case x of by_continue a \<Rightarrow> StateRelMonad.ret a | by_break _ \<Rightarrow> (\<lambda>_ _ _. False))"

definition break_case :: "('a,'b) CntOrBrk \<Rightarrow> ('s,'b) program" where
  "break_case x = (case x of by_continue _ \<Rightarrow> (\<lambda>_ _ _. False) | by_break b \<Rightarrow> StateRelMonad.ret b)"

lemma Hoare_sum:
  fixes P c Q R
  assumes "Hoare P (StateRelMonad.bind c continue_case) Q"
    "Hoare P (StateRelMonad.bind c break_case) R"
  shows "Hoare P c (\<lambda>x s. case x of by_continue a \<Rightarrow> Q a s | by_break b \<Rightarrow> R b s)"
proof (unfold Hoare_def, intro allI impI)
  fix s x t
  assume pre: "P s" and run: "c s x t"
  show "case x of by_continue a \<Rightarrow> Q a t | by_break b \<Rightarrow> R b t"
  proof (cases x)
    case (by_continue a)
    have cb: "StateRelMonad.bind c continue_case s a t"
      unfolding StateRelMonad.bind_def
      by (rule exI[where x="by_continue a"]; rule exI[where x=t];
          simp add: continue_case_def StateRelMonad.ret_def run[unfolded by_continue])
    have "Q a t" using assms(1) pre cb unfolding Hoare_def by blast
    then show ?thesis by (simp add: by_continue)
  next
    case (by_break b)
    have cb: "StateRelMonad.bind c break_case s b t"
      unfolding StateRelMonad.bind_def
      by (rule exI[where x="by_break b"]; rule exI[where x=t];
          simp add: break_case_def StateRelMonad.ret_def run[unfolded by_break])
    have "R b t" using assms(2) pre cb unfolding Hoare_def by blast
    then show ?thesis by (simp add: by_break)
  qed
qed

lemma Hoare_empty: "Hoare P (\<lambda>_ _ _. False) Q"
  by (simp add: Hoare_def)

lemma Hoare_cnt_cnt:
  "(\<And>s. P s \<Longrightarrow> Q a s) \<Longrightarrow> Hoare P (continue_case (by_continue a)) Q"
  by (simp add: continue_case_def Hoare_ret')

lemma Hoare_brk_brk:
  "(\<And>s. P s \<Longrightarrow> Q b s) \<Longrightarrow> Hoare P (break_case (by_break b)) Q"
  by (simp add: break_case_def Hoare_ret')

lemma Hoare_brk_cnt: "Hoare P (break_case (by_continue a)) Q"
  by (simp add: break_case_def Hoare_empty)

lemma Hoare_cnt_brk: "Hoare P (continue_case (by_break b)) Q"
  by (simp add: continue_case_def Hoare_empty)

theorem Hoare_proequiv:
  fixes c1 c2 P Q
  shows "c1 = c2 \<Longrightarrow> Hoare P c1 Q \<Longrightarrow> Hoare P c2 Q"
  unfolding Hoare_def  by blast

theorem Hoare_post_true:
  fixes P c
  shows "Hoare P c (\<lambda>_ _. True)"
  unfolding Hoare_def  by blast

theorem Hoare_progrefine:
  fixes c1 c2 P Q
  shows "c2 \<le> c1 \<Longrightarrow> Hoare P c1 Q \<Longrightarrow> Hoare P c2 Q"
  unfolding Hoare_def le_fun_def le_bool_def by blast

theorem Hoare_skip:
  fixes P c f Q
  shows "(\<And>a. Hoare (\<lambda>_. True) (f a) Q) \<Longrightarrow> Hoare P (StateRelMonad.bind c f) Q"
  unfolding Hoare_def StateRelMonad.bind_def by blast

theorem Hoare_stateless:
  fixes P c Q
  shows "(P \<Longrightarrow> Hoare (\<lambda>_. True) c Q) \<Longrightarrow> Hoare (\<lambda>_. P) c Q"
  unfolding Hoare_def  by blast

theorem Hoare_stateless':
  fixes P P' c Q
  shows "(P \<longrightarrow> Hoare P' c Q) \<longleftrightarrow> Hoare (\<lambda>s. P' s \<and> P) c Q"
  unfolding Hoare_def  by blast

theorem Hoare_update_bind:
  fixes P f c Q
  shows "(\<And>s1. P s1 \<Longrightarrow> Hoare (\<lambda>s2. f s1 s2) c Q) \<Longrightarrow> Hoare P (StateRelMonad.bind (update f) (\<lambda>_. c)) Q"
  unfolding Hoare_def StateRelMonad.bind_def update_def by blast

lemma Hoare_programequiv_iff_Proper:
  fixes P
  shows "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) (Hoare P)"
  by (auto simp: Proper_def respectful_def ; blast)

theorem Hoare_equiv_iff:
  fixes P c1 c2 Q
  shows "c1 = c2 \<Longrightarrow> (Hoare P c1 Q \<longleftrightarrow> Hoare P c2 Q)"
  unfolding Hoare_def  by blast

theorem Hoare_state_intro:
  fixes P c Q
  shows "(\<And>s0. P s0 \<Longrightarrow> Hoare (\<lambda>s. s = s0) c Q) \<Longrightarrow> Hoare P c Q"
  unfolding Hoare_def  by blast

theorem Hoare_step_s:
  fixes s0 c
  shows "Hoare (\<lambda>s. s = s0) c (\<lambda>a s1. c s0 a s1)"
  unfolding Hoare_def  by blast

theorem Hoare_update_s:
  fixes s0 f
  shows "Hoare (\<lambda>s. s = s0) (update f) (\<lambda>_ s1. f s0 s1)"
  unfolding Hoare_def update_def by blast

theorem Hoare_update':
  fixes s0 f
  shows "Hoare (\<lambda>s. s = s0) (update' f) (\<lambda>_ s1. s1 = f s0)"
  unfolding Hoare_def update'_def update_def by blast

theorem Hoare_assume_s:
  fixes s0 Q
  shows "Hoare (\<lambda>s. s = s0) (test Q) (\<lambda>_ s1. s1 = s0 \<and> Q s0)"
  unfolding Hoare_def test_def by blast

theorem Hoare_get_s:
  fixes s0 Pa
  shows "Hoare (\<lambda>s. s = s0) (get Pa) (\<lambda>a s1. s1 = s0 \<and> Pa s0 a)"
  unfolding Hoare_def get_def by blast

theorem Hoare_get':
  fixes s0 fa
  shows "Hoare (\<lambda>s. s = s0) (get' fa) (\<lambda>a s1. s1 = s0 \<and> a = fa s0)"
  unfolding Hoare_def get'_def get_def by blast

lemma dictionary_bind_assoc:
  "Monad.bind state_rel_monad (Monad.bind state_rel_monad c f) g =
    Monad.bind state_rel_monad c (\<lambda>a. Monad.bind state_rel_monad (f a) g)"
  by (simp add: state_rel_monad_def bind_assoc)
lemma dictionary_bind_ret_l:
  "Monad.bind state_rel_monad (Monad.ret state_rel_monad a) f = f a"
  by (simp add: state_rel_monad_def bind_ret_left)
lemma dictionary_bind_ret_r:
  "Monad.bind state_rel_monad c (Monad.ret state_rel_monad) = c"
  by (simp add: state_rel_monad_def bind_ret_right)
lemma dictionary_Hoare_bind:
  assumes first: "Hoare P c Q" and second: "\<And>a. Hoare (Q a) (f a) R"
  shows "Hoare P (Monad.bind state_rel_monad c f) R"
  unfolding state_rel_monad_def
  by (simp only: Monad.dictionary_bind; rule Hoare_bind[OF first second])
method_setup hoare_bind = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (fn i => FIRST [resolve_tac ctxt [@{thm Hoare_bind}] i,
      resolve_tac ctxt [@{thm dictionary_Hoare_bind}] i] THEN resolve_tac ctxt [first] i))
\<close> "Apply a supplied StateRel specification to the first bind component"
lemmas source_hoare_macros =
  continue_def[folded dictionary_ret_evaluation]
  break_def[folded dictionary_ret_evaluation]
  StateRelBasic.If_def[folded dictionary_bind_evaluation]
  if_else_def[folded dictionary_bind_evaluation]
method_setup source_hoare_unfold = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms source_hoare_macros}))
\<close> "Unfold exactly the macros used by StateRel Hoare steps"
method_setup source_hoare_assoc = \<open>
  Scan.succeed (Monad_Methods.loop_method @{thms prog_nf_dictionary_assoc} NONE)
\<close> "Rewrite one source associativity instance"
method_setup source_hoare_choice_bind = \<open>
  Scan.succeed (Monad_Methods.loop_method @{thms prog_nf_dictionary_choice} NONE)
\<close> "Rewrite one source bind/choice instance"
method_setup source_hoare_return_bind = \<open>
  Scan.succeed (Monad_Methods.loop_method @{thms prog_nf_dictionary_ret} NONE)
\<close> "Rewrite one source left-unit instance"
lemmas dictionary_Hoare_any_bind = Hoare_any_bind[folded dictionary_bind_evaluation]
lemmas dictionary_Hoare_assume_bind = Hoare_assume_bind[folded dictionary_bind_evaluation]
lemmas dictionary_Hoare_assume_bind' = Hoare_assume_bind'[folded dictionary_bind_evaluation]
lemma dictionary_Hoare_ret:
  "(\<And>s. P s \<Longrightarrow> Q a s) \<Longrightarrow> Hoare P (Monad.ret state_rel_monad a) Q"
  by (auto simp: state_rel_monad_def Hoare_def StateRelMonad.ret_def)
method_setup hoare_bind' = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (SELECT_GOAL (let val i = 1 in FIRST [resolve_tac ctxt [@{thm Hoare_bind}] i,
      resolve_tac ctxt [@{thm dictionary_Hoare_bind}] i] THEN
      resolve_tac ctxt [first] i THEN
      ALLGOALS (simp_tac (put_simpset HOL_basic_ss ctxt addsimps
        @{thms unit_all_eq1 unit_all_eq2})) end)))
\<close> "Unit-continuation variant of the supplied first-component rule"
method hoare_conj =
  (match conclusion in "Hoare _ _ (\<lambda>a s. _ \<and> _)" \<Rightarrow>
    \<open>rule Hoare_conj; (hoare_conj?)\<close>)
method hoare_intros = (rule Hoare_pre_ex)
method stateless_intros =
  (((rule Hoare_stateless'[THEN iffD1], (intro allI impI)?)+)?,
   (rule Hoare_stateless)?, (intro allI impI)?)
method intro_state = (rule Hoare_state_intro)
method hoare_step =
  (source_hoare_unfold,
   ((match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (Monad.bind state_rel_monad _ _) _) _" \<Rightarrow>
      \<open>source_hoare_assoc, (hoare_step?)\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (choice _ _) _) _" \<Rightarrow>
      \<open>source_hoare_choice_bind, (hoare_step?)\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (Monad.ret state_rel_monad _) _) _" \<Rightarrow>
      \<open>source_hoare_return_bind\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (any _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_any_bind\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (get _) _) _" \<Rightarrow>
      \<open>hoare_bind Hoare_get\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (update _) _) _" \<Rightarrow>
      \<open>hoare_bind Hoare_update, rule Hoare_pre_ex\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (test' _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assume_bind'\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (test _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assume_bind\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad _ _) _" \<Rightarrow>
      \<open>hoare_bind Hoare_step, rule Hoare_pre_ex\<close>)
   | (match conclusion in "Hoare _ (choice _ _) _" \<Rightarrow> \<open>rule Hoare_choice\<close>)
   | (match conclusion in "Hoare _ (Monad.ret state_rel_monad _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_ret\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_cnt_cnt\<close>)
   | (match conclusion in "Hoare _ (break_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_brk_brk\<close>)
   | (match conclusion in "Hoare _ (break_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_brk_cnt\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_cnt_brk\<close>)))
method hoare_auto =
  (source_hoare_unfold,
   ((match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (Monad.bind state_rel_monad _ _) _) _" \<Rightarrow>
      \<open>source_hoare_assoc, (hoare_auto?)\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (choice _ _) _) _" \<Rightarrow>
      \<open>source_hoare_choice_bind, (hoare_auto?)\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (Monad.ret state_rel_monad _) _) _" \<Rightarrow>
      \<open>source_hoare_return_bind; (hoare_auto?)\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (any _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_any_bind; (hoare_auto?)\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (get _) _) _" \<Rightarrow>
      \<open>hoare_bind Hoare_get; (hoare_auto?)\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (update _) _) _" \<Rightarrow>
      \<open>hoare_bind Hoare_update, rule Hoare_pre_ex; (hoare_auto?)\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (test' _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assume_bind'; (hoare_auto?)\<close>)
   | (match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (test _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assume_bind; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (choice _ _) _" \<Rightarrow> \<open>rule Hoare_choice; (hoare_auto?)\<close>)
   | (match conclusion in "Hoare _ (Monad.ret state_rel_monad _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_ret\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_cnt_cnt\<close>)
   | (match conclusion in "Hoare _ (break_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_brk_brk\<close>)
   | (match conclusion in "Hoare _ (break_case (by_continue _)) _" \<Rightarrow> \<open>rule Hoare_brk_cnt\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_break _)) _" \<Rightarrow> \<open>rule Hoare_cnt_brk\<close>)), Monad.source_auto)
method hoare_skip = (((rule Hoare_skip; hoare_auto)+)?)
method_setup monad_law = \<open>
  Scan.succeed (Monad_Methods.goal_method
    (K @{thms dictionary_bind_assoc dictionary_bind_ret_l dictionary_bind_ret_r}))
\<close> "Apply the StateRel associativity and unit equations, retaining residual goals"
method intro_bound = ((rule ext)?, (intro allI impI)?)
lemmas source_equiv_macros =
  continue_def[folded dictionary_ret_evaluation]
  break_def[folded dictionary_ret_evaluation]
  continue_case_def[folded dictionary_ret_evaluation]
  break_case_def[folded dictionary_ret_evaluation]
method_setup source_equiv_unfold = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms source_equiv_macros}))
\<close> "Unfold exactly the source equivalence macros"
lemmas dictionary_bind_equiv = bind_equiv[folded dictionary_bind_evaluation]
method source_easy =
  (solves \<open>(intro allI impI conjI)?; (assumption | rule refl | erule FalseE)\<close>)
method source_equiv_repeat =
  ((monad_law,
    (source_easy | (rule dictionary_bind_equiv; (source_easy | (intro_bound, source_equiv_repeat)))))?)
method monad_equiv = (source_equiv_unfold, source_equiv_repeat)
method_setup hoare_new_pre = \<open>
  Args.term >> (fn p => Monad_Methods.instantiate_rule @{thm Hoare_conseq_pre} [("P2", p)])
\<close> "Use the supplied intermediate StateRel precondition"
method_setup hoare_new_post = \<open>
  Args.term >> (fn q => Monad_Methods.instantiate_rule @{thm Hoare_conseq_post} [("Q2", q)])
\<close> "Use the supplied intermediate StateRel postcondition"
method_setup hoare_new_pre_post = \<open>
  Args.term -- Args.term >> (fn (p,q) =>
    Monad_Methods.instantiate_rule @{thm Hoare_conseq} [("P2", p), ("Q2", q)])
\<close> "Use supplied intermediate StateRel precondition and postcondition"
method_setup hoare_cons_pre = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method (SOME @{thm Hoare_conseq_pre}) NONE first)
\<close> "Apply a supplied specification after source consequence rules"
method_setup hoare_cons_post = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method NONE (SOME @{thm Hoare_conseq_post}) first)
\<close> "Apply a supplied specification after source consequence rules"
method_setup hoare_cons = \<open>
  Attrib.thm >> (fn first => Monad_Methods.consequence_method (SOME @{thm Hoare_conseq_pre}) (SOME @{thm Hoare_conseq_post}) first)
\<close> "Apply a supplied specification after source consequence rules"
lemma source_Hoare_equiv_apply:
  "c1=c2 \<Longrightarrow> Hoare P c1 Q \<Longrightarrow> Hoare P c2 Q"
  by simp
method_setup hoare_apply = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (SELECT_GOAL (resolve_tac ctxt [@{thm source_Hoare_equiv_apply}] 1 THEN
      resolve_tac ctxt [first] 2 THEN
      ALLGOALS (fn i => SELECT_GOAL
        (NO_CONTEXT_TACTIC ctxt
          (Method.method_cmd ctxt (Token.make_src (@{method monad_equiv}, Position.none) []) ctxt [])) i))))
\<close> "Apply a supplied specification and normalize the source program equivalence"
method_setup hoare_bind_cons = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (SELECT_GOAL (let val i = 1 in resolve_tac ctxt [@{thm dictionary_Hoare_bind}] i THEN
      resolve_tac ctxt [@{thm Hoare_conseq_pre}] i THEN
      resolve_tac ctxt [first] (i+1) THEN
      ALLGOALS (asm_full_simp_tac ctxt THEN' Monad_Methods.source_tauto_tac ctxt) end)))
\<close> "Bind a supplied specification with the source precondition consequence rule"
method hoare_single_s =
  ((match conclusion in "Hoare _ (Monad.ret state_rel_monad _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_ret | hoare_cons_post dictionary_Hoare_ret\<close>)
   | (match conclusion in "Hoare _ (any _) _" \<Rightarrow> \<open>rule Hoare_any | hoare_cons_post Hoare_any\<close>)
   | (match conclusion in "Hoare _ (get _) _" \<Rightarrow> \<open>rule Hoare_get_s | hoare_cons_post Hoare_get_s\<close>)
   | (match conclusion in "Hoare _ (get' _) _" \<Rightarrow> \<open>rule Hoare_get' | hoare_cons_post Hoare_get'\<close>)
   | (match conclusion in "Hoare _ (update _) _" \<Rightarrow> \<open>rule Hoare_update_s | hoare_cons_post Hoare_update_s\<close>)
   | (match conclusion in "Hoare _ (update' _) _" \<Rightarrow> \<open>rule Hoare_update' | hoare_cons_post Hoare_update'\<close>)
   | (match conclusion in "Hoare _ (test' _) _" \<Rightarrow> \<open>rule Hoare_assume' | hoare_cons_post Hoare_assume'\<close>)
   | (match conclusion in "Hoare _ (test _) _" \<Rightarrow> \<open>rule Hoare_assume_s | hoare_cons_post Hoare_assume_s\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_continue _)) _" \<Rightarrow>
      \<open>rule Hoare_cnt_cnt | hoare_cons_post Hoare_cnt_cnt\<close>)
   | (match conclusion in "Hoare _ (break_case (by_break _)) _" \<Rightarrow>
      \<open>rule Hoare_brk_brk | hoare_cons_post Hoare_brk_brk\<close>)
   | (match conclusion in "Hoare _ (break_case (by_continue _)) _" \<Rightarrow>
      \<open>rule Hoare_brk_cnt | hoare_cons_post Hoare_brk_cnt\<close>)
   | (match conclusion in "Hoare _ (continue_case (by_break _)) _" \<Rightarrow>
      \<open>rule Hoare_cnt_brk | hoare_cons_post Hoare_cnt_brk\<close>))
method hoare_auto_s =
  (source_hoare_unfold,
   ((match conclusion in
      "Hoare _ (Monad.bind state_rel_monad (Monad.bind state_rel_monad _ _) _) _" \<Rightarrow>
      \<open>source_hoare_assoc, (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (choice _ _) _) _" \<Rightarrow>
      \<open>source_hoare_choice_bind, (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (Monad.ret state_rel_monad _) _) _" \<Rightarrow>
      \<open>source_hoare_return_bind; (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (any _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_any_bind; (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (get _) _) _" \<Rightarrow>
      \<open>hoare_bind Hoare_get_s; rule Hoare_stateless'; hypsubst; (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (get' _) _) _" \<Rightarrow>
      \<open>hoare_bind Hoare_get'; rule Hoare_stateless'; hypsubst; (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (update _) _) _" \<Rightarrow>
      \<open>hoare_bind' Hoare_update_s; rule Hoare_state_intro; (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (update' _) _) _" \<Rightarrow>
      \<open>hoare_bind' Hoare_update'; (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (test' _) _) _" \<Rightarrow>
      \<open>rule dictionary_Hoare_assume_bind'; (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (Monad.bind state_rel_monad (test _) _) _" \<Rightarrow>
      \<open>hoare_bind' Hoare_assume_s; rule Hoare_stateless'; (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ (choice _ _) _" \<Rightarrow> \<open>rule Hoare_choice; (hoare_auto_s?)\<close>)
   | (match conclusion in "Hoare _ _ _" \<Rightarrow> \<open>hoare_single_s\<close>)); Monad.source_auto)

theorem Hoare_fix:
  fixes P Q F a
  assumes step: "\<And>W. (\<And>a. Hoare (P a) (W a) (Q a)) \<Longrightarrow>
    (\<And>a. Hoare (P a) (F W a) (Q a))"
  shows "Hoare (P a) (function_Rec F a) (Q a)"
proof -
  have I: "\<And>a. Hoare (P a) (((F ^^ n) Orderings.bot) a) (Q a)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n) show ?case using step[OF Suc.IH] by simp
  qed
  show ?thesis using I unfolding Hoare_def function_Rec_native_iff by blast
qed

theorem Hoare_fix':
  fixes P Q F
  assumes step: "\<And>W. Hoare P W Q \<Longrightarrow> Hoare P (F W) Q"
  shows "Hoare P (program_Rec F) Q"
proof -
  have I: "Hoare P ((F ^^ n) Orderings.bot) Q" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n) show ?case using step[OF Suc.IH] by simp
  qed
  show ?thesis using I unfolding Hoare_def program_Rec_native_iff by blast
qed

theorem Hoare_fix_logicv:
  fixes F P Q a c
  assumes step: "\<And>W. (\<And>a c. Hoare (P a c) (W a) (Q a c)) \<Longrightarrow>
    (\<And>a c. Hoare (P a c) (F W a) (Q a c))"
  shows "Hoare (P a c) (function_Rec F a) (Q a c)"
proof -
  have I: "\<And>a c. Hoare (P a c) (((F ^^ n) Orderings.bot) a) (Q a c)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n) show ?case using step[OF Suc.IH] by simp
  qed
  show ?thesis using I unfolding Hoare_def function_Rec_native_iff by blast
qed

theorem Hoare_fix_logicv_conj:
  fixes F P1 Q1 a c P2 Q2
  assumes known: "\<And>a d. Hoare (P2 a d) (function_Rec F a) (Q2 a d)"
    and step: "\<And>W. (\<And>a d. Hoare (P2 a d) (W a) (Q2 a d)) \<Longrightarrow>
      (\<And>a c. Hoare (P1 a c) (W a) (Q1 a c)) \<Longrightarrow>
      (\<And>a c. Hoare (P1 a c) (F W a) (Q1 a c))"
  shows "Hoare (P1 a c) (function_Rec F a) (Q1 a c)"
proof -
  have K: "Hoare (P2 a d) (((F ^^ n) Orderings.bot) a) (Q2 a d)" for n a d
    using known unfolding Hoare_def function_Rec_native_iff by blast
  have I: "\<And>a c. Hoare (P1 a c) (((F ^^ n) Orderings.bot) a) (Q1 a c)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n) show ?case using step[OF K Suc.IH] by (simp add: bot_fun_def)
  qed
  show ?thesis using I unfolding Hoare_def function_Rec_native_iff by blast
qed

theorem Hoare_fix_logicv_conj':
  fixes F P1 Q1 a c P2 Q2
  assumes known: "\<And>a d. Hoare (P2 a d) (function_Rec F a) (Q2 a d)"
    and step: "\<And>W. (\<And>a d. Hoare (P2 a d) (W a) (Q2 a d)) \<Longrightarrow>
      (\<And>a c. Hoare (P1 a c) (W a) (Q1 a c)) \<Longrightarrow>
      (\<And>a d. Hoare (P2 a d) (F W a) (Q2 a d)) \<Longrightarrow>
      (\<And>a c. Hoare (P1 a c) (F W a) (Q1 a c))"
  shows "Hoare (P1 a c) (function_Rec F a) (Q1 a c)"
proof -
  have K: "Hoare (P2 a d) (((F ^^ n) Orderings.bot) a) (Q2 a d)" for n a d
    using known unfolding Hoare_def function_Rec_native_iff by blast
  have I: "\<And>a c. Hoare (P1 a c) (((F ^^ n) Orderings.bot) a) (Q1 a c)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n)
    have nextK: "\<And>a d. Hoare (P2 a d) (F ((F ^^ n) Orderings.bot) a) (Q2 a d)"
      using K[where n="Suc n"] by simp
    show ?case using step[OF K Suc.IH nextK] by (simp add: bot_fun_def)
  qed
  show ?thesis using I unfolding Hoare_def function_Rec_native_iff by blast
qed

theorem Hoare_fix_mutual_conj:
  fixes F P1 P2 Q1 Q2 a
  assumes first: "\<And>W a. (\<And>a. Hoare (P1 a) (W a) (Q1 a)) \<Longrightarrow>
    (\<And>a. Hoare (P2 a) (W a) (Q2 a)) \<Longrightarrow> Hoare (P1 a) (F W a) (Q1 a)"
    and second: "\<And>W a. (\<And>a. Hoare (P1 a) (W a) (Q1 a)) \<Longrightarrow>
    (\<And>a. Hoare (P2 a) (W a) (Q2 a)) \<Longrightarrow> Hoare (P2 a) (F W a) (Q2 a)"
  shows "Hoare (P1 a) (function_Rec F a) (Q1 a) \<and> Hoare (P2 a) (function_Rec F a) (Q2 a)"
proof -
  have I: "\<And>a. Hoare (P1 a) (((F ^^ n) Orderings.bot) a) (Q1 a) \<and>
      Hoare (P2 a) (((F ^^ n) Orderings.bot) a) (Q2 a)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n)
    have I1: "\<And>a. Hoare (P1 a) (((F ^^ n) Orderings.bot) a) (Q1 a)" using Suc.IH by blast
    have I2: "\<And>a. Hoare (P2 a) (((F ^^ n) Orderings.bot) a) (Q2 a)" using Suc.IH by blast
    show ?case using first[OF I1 I2] second[OF I1 I2] by (simp add: bot_fun_def)
  qed
  show ?thesis using I unfolding Hoare_def function_Rec_native_iff by blast
qed

theorem Hoare_fix_fun:
  fixes P1 P2 Q1 Q2 f F a
  assumes fm: "Set_Fixpoint_Operations.mono (\<le>) (\<le>) f"
    and known: "\<And>a. Hoare (P1 a) (f (function_Rec F) a) (Q1 a)"
    and step: "\<And>W. (\<And>a. Hoare (P1 a) (f W a) (Q1 a)) \<Longrightarrow>
      (\<And>a. Hoare (P2 a) (W a) (Q2 a)) \<Longrightarrow>
      (\<And>a. Hoare (P2 a) (F W a) (Q2 a))"
  shows "Hoare (P2 a) (function_Rec F a) (Q2 a)"
proof -
  have bound: "((F ^^ n) Orderings.bot) \<le> function_Rec F" for n
    by (subst Rec_native_equation; rule SUP_upper; simp)
  have image_bound: "f ((F ^^ n) Orderings.bot) \<le> f (function_Rec F)" for n
    using fm bound unfolding Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] by blast
  have K: "Hoare (P1 a) (f ((F ^^ n) Orderings.bot) a) (Q1 a)" for n a
    using image_bound[of n] known[of a] unfolding Hoare_def le_fun_def le_bool_def by blast
  have I: "\<And>a. Hoare (P2 a) (((F ^^ n) Orderings.bot) a) (Q2 a)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n) show ?case using step[OF K Suc.IH] by (simp add: bot_fun_def)
  qed
  show ?thesis using I unfolding Hoare_def function_Rec_native_iff by blast
qed

theorem Hoare_fix_fun':
  fixes P1 P2 Q1 Q2 f F
  assumes fm: "Set_Fixpoint_Operations.mono (\<le>) (\<le>) f"
    and known: "Hoare P1 (f (program_Rec F)) Q1"
    and step: "\<And>W. Hoare P1 (f W) Q1 \<Longrightarrow> Hoare P2 W Q2 \<Longrightarrow> Hoare P2 (F W) Q2"
  shows "Hoare P2 (program_Rec F) Q2"
proof -
  have bound: "((F ^^ n) Orderings.bot) \<le> program_Rec F" for n
    by (subst Rec_native_equation; rule SUP_upper; simp)
  have image_bound: "f ((F ^^ n) Orderings.bot) \<le> f (program_Rec F)" for n
    using fm bound unfolding Set_Fixpoint_Operations.mono_def[unfolded Proper_def respectful_def] by blast
  have K: "Hoare P1 (f ((F ^^ n) Orderings.bot)) Q1" for n
    by (rule Hoare_progrefine[OF image_bound known])
  have I: "Hoare P2 ((F ^^ n) Orderings.bot) Q2" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n) show ?case using step[OF K Suc.IH] by (simp add: bot_fun_def)
  qed
  show ?thesis using I unfolding Hoare_def program_Rec_native_iff by blast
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
  fixes F fs Fspecs
  assumes known: "list_all (monad_sat_funcspec (function_Rec F)) Fspecs"
    and step: "\<And>W. list_all (monad_sat_funcspec W) Fspecs \<Longrightarrow>
      (\<And>a lv. lv \<in> mFS_lv fs \<Longrightarrow> Hoare (mFS_pre fs a lv) (W a) (mFS_Post fs a lv)) \<Longrightarrow>
      (\<And>a lv. lv \<in> mFS_lv fs \<Longrightarrow> Hoare (mFS_pre fs a lv) (F W a) (mFS_Post fs a lv))"
    and valid: "lv \<in> mFS_lv fs"
  shows "Hoare (mFS_pre fs a lv) (function_Rec F a) (mFS_Post fs a lv)"
proof -
  have K: "list_all (monad_sat_funcspec ((F ^^ n) Orderings.bot)) Fspecs" for n
    using known unfolding list_all_iff monad_sat_funcspec_def Hoare_def function_Rec_native_iff by blast
  have I: "\<And>a lv. lv \<in> mFS_lv fs \<Longrightarrow>
    Hoare (mFS_pre fs a lv) (((F ^^ n) Orderings.bot) a) (mFS_Post fs a lv)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n) show ?case using step[OF K Suc.IH] Suc.prems by simp
  qed
  show ?thesis using I valid unfolding Hoare_def function_Rec_native_iff by blast
qed

lemmas Hoare_Rec = Hoare_fix
lemmas Hoare_Rec_prog = Hoare_fix'
lemmas Hoare_Rec_logicv = Hoare_fix_logicv
lemmas Hoare_Rec_logicv_conj' = Hoare_fix_logicv_conj'
lemmas Hoare_Rec_fspecs = Hoare_fix_logicv_fspecs

method_setup hoare_rec = \<open>
  Args.term -- Args.term >> (fn (p,q) =>
    Monad_Methods.instantiate_rule @{thm Hoare_Rec} [("P", p), ("Q", q)])
\<close> "Apply the StateRel function-SetsFixedpoints_Operations.Rec rule with explicit invariant and postcondition family"
method_setup hoare_fix_nolv_auto = \<open>
  Args.typ >> (fn A =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name SetsFixedpoints_Operations.Rec}
      @{const_name SetsFixedpoints_Operations.Lfix} @{thm SetsFixedpoints_Operations.Rec_def} @{thm Hoare_fix[unfolded SetsFixedpoints_Operations.Rec_def]}
      "P" "Q" A NONE)
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_fix_lv_auto = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name SetsFixedpoints_Operations.Rec}
      @{const_name SetsFixedpoints_Operations.Lfix} @{thm SetsFixedpoints_Operations.Rec_def} @{thm Hoare_fix_logicv[unfolded SetsFixedpoints_Operations.Rec_def]}
      "P" "Q" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_fix_lv_auto_conj = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name SetsFixedpoints_Operations.Rec}
      @{const_name SetsFixedpoints_Operations.Lfix} @{thm SetsFixedpoints_Operations.Rec_def} @{thm Hoare_fix_logicv_conj'[unfolded SetsFixedpoints_Operations.Rec_def]}
      "P1" "Q1" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_fix_lv_auto_conj' = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name SetsFixedpoints_Operations.Rec}
      @{const_name SetsFixedpoints_Operations.Lfix} @{thm SetsFixedpoints_Operations.Rec_def} @{thm Hoare_fix_logicv_conj'[unfolded SetsFixedpoints_Operations.Rec_def]}
      "P1" "Q1" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_rec_nolv_auto = \<open>
  Args.typ >> (fn A =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name SetsFixedpoints_Operations.Rec}
      @{const_name SetsFixedpoints_Operations.Lfix} @{thm SetsFixedpoints_Operations.Rec_def} @{thm Hoare_fix[unfolded SetsFixedpoints_Operations.Rec_def]}
      "P" "Q" A NONE)
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_rec_lv_auto = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name SetsFixedpoints_Operations.Rec}
      @{const_name SetsFixedpoints_Operations.Lfix} @{thm SetsFixedpoints_Operations.Rec_def} @{thm Hoare_fix_logicv[unfolded SetsFixedpoints_Operations.Rec_def]}
      "P" "Q" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"
method_setup hoare_rec_lv_auto_conj' = \<open>
  Args.typ -- Args.typ -- Args.term >> (fn ((A, C), c) =>
    Monad_Methods.hoare_fix_auto_method @{const_name Hoare} @{const_name SetsFixedpoints_Operations.Rec}
      @{const_name SetsFixedpoints_Operations.Lfix} @{thm SetsFixedpoints_Operations.Rec_def} @{thm Hoare_fix_logicv_conj'[unfolded SetsFixedpoints_Operations.Rec_def]}
      "P1" "Q1" A (SOME (C, c)))
\<close> "Abstract source argument/local-value occurrences into recursive Hoare predicates"

theorem Hoare_whileP:
  fixes cond body P
  assumes H: "Hoare (\<lambda>s. cond s \<and> P s) body (\<lambda>_ s. P s)"
  shows "Hoare P (whileP cond body) (\<lambda>_ s. P s \<and> \<not> cond s)"
  unfolding whileP_def
proof (rule Hoare_fix')
  fix W
  assume I: "Hoare P W (\<lambda>(_::unit) s. P s \<and> \<not> cond s)"
  have active: "Hoare (\<lambda>s. cond s \<and> P s)
      (StateRelMonad.bind body (\<lambda>_. W)) (\<lambda>_ s. P s \<and> \<not> cond s)"
    by (rule Hoare_bind[OF H]) (use I in simp)
  have inactive: "Hoare (\<lambda>s. \<not> cond s \<and> P s)
      (StateRelMonad.ret ()) (\<lambda>_ s. P s \<and> \<not> cond s)"
    by (rule Hoare_ret') auto
  show "Hoare P (whileP_f cond body W) (\<lambda>_ s. P s \<and> \<not> cond s)"
    unfolding whileP_f_def
    by (rule Hoare_choice[OF Hoare_assume_bind[OF active] Hoare_assume_bind[OF inactive]])
qed

theorem Hoare_whileretP:
  fixes cond body P a
  assumes H: "\<And>a. Hoare (\<lambda>s. cond a s \<and> P a s) (body a) P"
  shows "Hoare (P a) (whileretP cond body a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
  unfolding whileretP_def
proof (rule Hoare_fix)
  fix W a
  assume I: "\<And>a. Hoare (P a) (W a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
  have active: "Hoare (\<lambda>s. cond a s \<and> P a s)
      (StateRelMonad.bind (body a) W) (\<lambda>a s. P a s \<and> \<not> cond a s)"
    by (rule Hoare_bind[OF H]) (rule I)
  have inactive: "Hoare (\<lambda>s. \<not> cond a s \<and> P a s)
      (StateRelMonad.ret a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
    by (rule Hoare_ret') auto
  show "Hoare (P a) (whileretP_f cond body W a) (\<lambda>a s. P a s \<and> \<not> cond a s)"
    unfolding whileretP_f_def
    by (rule Hoare_choice[OF Hoare_assume_bind[OF active] Hoare_assume_bind[OF inactive]])
qed

theorem Hoare_while:
  fixes cond body P
  assumes C: "Hoare P cond (\<lambda>_ s. P s)" and H: "Hoare P body (\<lambda>_ s. P s)"
  shows "Hoare P (while cond body) (\<lambda>_ s. P s)"
  unfolding while_def
proof (rule Hoare_fix')
  fix W
  assume I: "Hoare P W (\<lambda>(_::unit) s. P s)"
  show "Hoare P (while_f cond body W) (\<lambda>_ s. P s)"
    unfolding while_f_def
  proof (rule Hoare_bind[OF C])
    fix x
    show "Hoare (\<lambda>s. P s)
      (if x then StateRelMonad.bind body (\<lambda>_. W) else StateRelMonad.ret ()) (\<lambda>_ s. P s)"
      by (cases x) (auto intro: Hoare_bind[OF H] Hoare_ret I)
  qed
qed

theorem Hoare_whileret:
  fixes cond body P a
  assumes C: "\<And>a. Hoare (P a) (cond a) (\<lambda>_ s. P a s)"
    and H: "\<And>a. Hoare (P a) (body a) P"
  shows "Hoare (P a) (whileret cond body a) P"
  unfolding whileret_def
proof (rule Hoare_fix)
  fix W a
  assume I: "\<And>a. Hoare (P a) (W a) P"
  show "Hoare (P a) (whileret_f cond body W a) P"
    unfolding whileret_f_def
  proof (rule Hoare_bind[OF C])
    fix x
    show "Hoare (\<lambda>s. P a s)
      (if x then StateRelMonad.bind (body a) W else StateRelMonad.ret a) P"
      by (cases x) (auto intro: Hoare_bind[OF H] Hoare_ret I)
  qed
qed

theorem Hoare_repeat_break:
  fixes body P Q
  assumes H: "\<And>a. Hoare (P a) (body a) (\<lambda>x s. case x of by_continue a \<Rightarrow> P a s | by_break b \<Rightarrow> Q b s)"
  shows "Hoare (P a) (repeat_break body a) Q"
  unfolding repeat_break_def
proof (rule Hoare_fix)
  fix W a
  assume I: "\<And>a. Hoare (P a) (W a) Q"
  show "Hoare (P a) (repeat_break_f body W a) Q"
    unfolding repeat_break_f_def
  proof (rule Hoare_bind[OF H])
    fix x
    show "Hoare (\<lambda>s. case x of by_continue a \<Rightarrow> P a s | by_break b \<Rightarrow> Q b s)
      (case x of by_continue a' \<Rightarrow> W a' | by_break b \<Rightarrow> StateRelMonad.ret b) Q"
      by (cases x) (simp_all add: I Hoare_ret)
  qed
qed

theorem Hoare_repeat_break':
  fixes body P Q
  assumes C: "\<And>a. Hoare (P a) (StateRelMonad.bind (body a) continue_case) P"
    and B: "\<And>a. Hoare (P a) (StateRelMonad.bind (body a) break_case) Q"
  shows "Hoare (P a) (repeat_break body a) Q"
  by (rule Hoare_repeat_break; rule Hoare_sum[OF C B])

lemma Hoare_repeat_break_noin:
  fixes body P Q
  assumes H: "Hoare P body (\<lambda>x s. case x of by_continue _ \<Rightarrow> P s | by_break b \<Rightarrow> Q b s)"
  shows "Hoare P (repeat_break_noin body) Q"
  unfolding repeat_break_noin_def
proof (rule Hoare_fix')
  fix W
  assume I: "Hoare P W Q"
  show "Hoare P (repeat_break_f_noinput body W) Q"
    unfolding repeat_break_f_noinput_def
  proof (rule Hoare_bind[OF H])
    fix x
    show "Hoare (\<lambda>s. case x of by_continue _ \<Rightarrow> P s | by_break b \<Rightarrow> Q b s)
      (case x of by_continue _ \<Rightarrow> W | by_break b \<Rightarrow> StateRelMonad.ret b) Q"
      by (cases x) (simp_all add: I Hoare_ret)
  qed
qed

lemma Hoare_range_iter':
  fixes f :: "int \<Rightarrow> 'a \<Rightarrow> ('s,'a) program"
    and P :: "int \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool"
    and lo hi :: int
  assumes initial: "lo \<le> hi"
    and body: "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow> Hoare (P i a) (f i a) (P (i+1))"
  shows "Hoare (P lo a) (range_iter lo hi f a) (P hi)"
proof -
  let ?Inv = "\<lambda>(i,a) s. P i a s \<and> lo \<le> i \<and> i \<le> hi"
  have invariant: "Hoare (?Inv ia) (function_Rec (range_iter_f hi f) ia) (P hi)" for ia
  proof (rule Hoare_fix)
    fix W :: "int \<times> 'a \<Rightarrow> ('s,'a) program" and ia :: "int \<times> 'a"
    assume IH: "\<And>ia. Hoare (?Inv ia) (W ia) (P hi)"
    obtain i a where shape: "ia = (i,a)" by (cases ia) auto
    show "Hoare (?Inv ia) (range_iter_f hi f W ia) (P hi)"
      unfolding shape Hoare_def
    proof (intro allI impI)
      fix st r en
      assume pre: "?Inv (i,a) st" and run: "range_iter_f hi f W (i,a) st r en"
      have bounds: "lo \<le> i" "i \<le> hi" and pa: "P i a st" using pre by auto
      consider (advance) d mid where "i < hi" "f i a st d mid" "W (i+1,d) mid r en"
        | (last) "hi \<le> i" "r = a" "st = en"
        using run unfolding range_iter_f_def choice_def StateRelMonad.bind_def test'_def StateRelMonad.ret_def
        by (auto; blast)
      then show "P hi r en"
      proof cases
        case (advance d mid)
        have bh: "Hoare (P i a) (f i a) (P (i+1))" by (rule body) (use bounds advance in auto)
        have pd: "P (i+1) d mid" using bh pa advance unfolding Hoare_def by blast
        have inv: "?Inv (i+1,d) mid" using pd bounds advance by auto
        show ?thesis using IH[of "(i+1,d)"] inv advance unfolding Hoare_def by blast
      next
        case last
        have "i = hi" using bounds last by auto
        with pa last show ?thesis by simp
      qed
    qed
  qed
  show ?thesis using invariant[of "(lo,a)"] initial unfolding range_iter_def Hoare_def by auto
qed

lemma Hoare_range_iter_break':
  fixes f :: "int \<Rightarrow> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program"
    and P :: "int \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> bool"
    and Q :: "'b \<Rightarrow> 's \<Rightarrow> bool"
    and lo hi :: int
  assumes initial: "lo \<le> hi"
    and body: "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow>
      Hoare (P i a) (f i a) (\<lambda>res s. case res of by_continue a \<Rightarrow> P (i+1) a s | by_break b \<Rightarrow> Q b s)"
  shows "Hoare (P lo a) (range_iter_break lo hi f a)
    (\<lambda>res s. case res of by_continue a \<Rightarrow> P hi a s | by_break b \<Rightarrow> Q b s)"
proof -
  let ?Inv = "\<lambda>(i,a) s. P i a s \<and> lo \<le> i \<and> i \<le> hi"
  let ?Post = "\<lambda>res s. case res of by_continue a \<Rightarrow> P hi a s | by_break b \<Rightarrow> Q b s"
  have invariant: "Hoare (?Inv ia) (function_Rec (range_iter_break_f hi f) ia) ?Post" for ia
  proof (rule Hoare_fix)
    fix W :: "int \<times> 'a \<Rightarrow> ('s,('a,'b) CntOrBrk) program" and ia :: "int \<times> 'a"
    assume IH: "\<And>ia. Hoare (?Inv ia) (W ia) ?Post"
    obtain i a where shape: "ia = (i,a)" by (cases ia) auto
    show "Hoare (?Inv ia) (range_iter_break_f hi f W ia) ?Post"
      unfolding shape Hoare_def
    proof (intro allI impI)
      fix st r en
      assume pre: "?Inv (i,a) st" and run: "range_iter_break_f hi f W (i,a) st r en"
      have bounds: "lo \<le> i" "i \<le> hi" and pa: "P i a st" using pre by auto
      consider (advance) d mid where "i < hi" "f i a st (by_continue d) mid" "W (i+1,d) mid r en"
        | (brk) b where "i < hi" "f i a st (by_break b) en" "r = by_break b"
        | (last) "hi \<le> i" "r = by_continue a" "st = en"
        using run
        apply (auto simp: range_iter_break_f_def choice_def StateRelMonad.bind_def test'_def
          StateRelMonad.ret_def break_def continue_def split: CntOrBrk.splits)
        subgoal for outcome by (cases outcome) auto
        done
      then show "?Post r en"
      proof cases
        case (advance d mid)
        have bh: "Hoare (P i a) (f i a) (\<lambda>res s. case res of by_continue a \<Rightarrow> P (i+1) a s | by_break b \<Rightarrow> Q b s)"
          by (rule body) (use bounds advance in auto)
        have pd: "P (i+1) d mid" using bh pa advance unfolding Hoare_def by fastforce
        have inv: "?Inv (i+1,d) mid" using pd bounds advance by auto
        show ?thesis using IH[of "(i+1,d)"] inv advance unfolding Hoare_def by blast
      next
        case (brk b)
        have bh: "Hoare (P i a) (f i a) (\<lambda>res s. case res of by_continue a \<Rightarrow> P (i+1) a s | by_break b \<Rightarrow> Q b s)"
          by (rule body) (use bounds brk in auto)
        have "Q b en" using bh pa brk unfolding Hoare_def by fastforce
        then show ?thesis by (simp add: brk)
      next
        case last
        have "i = hi" using bounds last by auto
        with pa last show ?thesis by simp
      qed
    qed
  qed
  show ?thesis using invariant[of "(lo,a)"] initial unfolding range_iter_break_def Hoare_def by auto
qed

lemma Hoare_range_iter:
  fixes f Q P lo hi a
  assumes "lo \<le> hi" "\<And>s. Q s \<Longrightarrow> P lo a s"
    "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow> Hoare (P i a) (f i a) (P (i+1))"
  shows "Hoare Q (range_iter lo hi f a) (P hi)"
proof -
  have core: "Hoare (P lo a) (range_iter lo hi f a) (P hi)"
    apply (rule Hoare_range_iter'[where f=f and P=P and lo=lo and hi=hi])
    using assms(1,3) by auto
  show ?thesis using core assms(2) unfolding Hoare_def by blast
qed

lemma Hoare_range_iter_break:
  fixes f P Q1 Q2 lo hi a
  assumes "lo \<le> hi" "\<And>s. Q1 s \<Longrightarrow> P lo a s"
    "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow>
      Hoare (P i a) (f i a) (\<lambda>res s. case res of by_continue a \<Rightarrow> P (i+1) a s | by_break b \<Rightarrow> Q2 b s)"
  shows "Hoare Q1 (range_iter_break lo hi f a)
    (\<lambda>res s. case res of by_continue a \<Rightarrow> P hi a s | by_break b \<Rightarrow> Q2 b s)"
proof -
  have core: "Hoare (P lo a) (range_iter_break lo hi f a)
    (\<lambda>res s. case res of by_continue a \<Rightarrow> P hi a s | by_break b \<Rightarrow> Q2 b s)"
    apply (rule Hoare_range_iter_break'[where f=f and P=P and Q=Q2 and lo=lo and hi=hi])
    using assms(1,3) by auto
  show ?thesis using core assms(2) unfolding Hoare_def by blast
qed

lemma range_iter_no_iter:
  fixes f P lo hi
  assumes "hi < lo"
  shows "Hoare (P a) (range_iter lo hi f a) P"
  apply (subst range_iter_unfold)
  using assms by (auto simp: Hoare_def choice_def test'_def StateRelMonad.bind_def StateRelMonad.ret_def)

theorem Hoare_forset:
  fixes P :: "('a \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> bool"
    and universe :: "'a \<Rightarrow> bool"
    and body :: "'a \<Rightarrow> ('s,unit) program"
  assumes proper: "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) P"
    and H: "\<And>done a. done \<le> universe \<Longrightarrow> universe a \<Longrightarrow> \<not> done a \<Longrightarrow>
      Hoare (P done) (body a) (\<lambda>_ s. P (\<lambda>x. done x \<or> x=a) s)"
  shows "Hoare (P (\<lambda>_. False)) (forset universe body) (\<lambda>_ s. P universe s)"
proof -
  let ?Done = "\<lambda>todo x. universe x \<and> \<not> todo x"
  let ?Inv = "\<lambda>todo s. P (?Done todo) s \<and> todo \<le> universe"
  have invariant: "Hoare (?Inv todo) (function_Rec (forset_f body) todo) (\<lambda>_ s. P universe s)" for todo
  proof (rule Hoare_fix)
    fix W :: "('a \<Rightarrow> bool) \<Rightarrow> ('s,unit) program" and todo :: "'a \<Rightarrow> bool"
    assume IH: "\<And>todo. Hoare (?Inv todo) (W todo) (\<lambda>(_::unit) s. P universe s)"
    show "Hoare (?Inv todo) (forset_f body W todo) (\<lambda>_ s. P universe s)"
      unfolding Hoare_def
    proof (intro allI impI)
      fix st r en
      assume pre: "?Inv todo st" and run: "forset_f body W todo st r en"
      have subset: "todo \<le> universe" and pd: "P (?Done todo) st" using pre by auto
      consider (step) a mid where "todo a" "body a st () mid" "W (\<lambda>x. todo x \<and> x \<noteq> a) mid r en"
        | (last) "todo = (\<lambda>_. False)" "st = en"
        using run by (auto simp: forset_f_def choice_def get_def test'_def StateRelMonad.bind_def StateRelMonad.ret_def; blast)
      then show "P universe en"
      proof cases
        case (step a mid)
        have ds: "?Done todo \<le> universe" by (auto simp: le_fun_def)
        have ua: "universe a" using subset step unfolding le_fun_def le_bool_def by blast
        have nd: "\<not> ?Done todo a" using step by simp
        have bh: "Hoare (P (?Done todo)) (body a) (\<lambda>_ s. P (\<lambda>x. ?Done todo x \<or> x=a) s)"
          by (rule H[OF ds ua nd])
        have after: "P (\<lambda>x. ?Done todo x \<or> x=a) mid" using bh pd step unfolding Hoare_def by blast
        have eqdone: "(\<lambda>x. ?Done todo x \<or> x=a) = ?Done (\<lambda>x. todo x \<and> x \<noteq> a)"
          using ua by (auto simp: fun_eq_iff)
        have inv: "?Inv (\<lambda>x. todo x \<and> x \<noteq> a) mid"
          using after subset by (auto simp: eqdone le_fun_def)
        show ?thesis using IH[of "\<lambda>x. todo x \<and> x \<noteq> a"] inv step unfolding Hoare_def by blast
      next
        case last
        with pd show ?thesis by simp
      qed
    qed
  qed
  have start: "?Inv universe st" if "P (\<lambda>_. False) st" for st
    using that by simp
  show ?thesis using invariant[of universe] start unfolding forset_def Hoare_def by blast
qed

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

locale StateRelMonadExample
begin

definition c1 :: "('s,nat) program \<Rightarrow> ('s,nat) program \<Rightarrow>
  ('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow>
  (nat \<Rightarrow> nat \<Rightarrow> ('s,nat) program) \<Rightarrow> ('s,nat) program" where
  "c1 f g p q h = StateRelMonad.bind f (\<lambda>x. StateRelMonad.bind (test p) (\<lambda>_.
    StateRelMonad.bind g (\<lambda>y. StateRelMonad.bind (test q) (\<lambda>_. h x y))))"

definition c2 :: "('s,nat) program \<Rightarrow> ('s,nat) program \<Rightarrow>
  ('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow>
  (nat \<Rightarrow> nat \<Rightarrow> ('s,nat) program) \<Rightarrow> ('s,nat) program" where
  "c2 f g p q h = StateRelMonad.bind
    (StateRelMonad.bind f (\<lambda>x. StateRelMonad.bind (test p) (\<lambda>_.
      StateRelMonad.bind g (\<lambda>y. StateRelMonad.bind (test q) (\<lambda>_. StateRelMonad.ret (x,y))))))
    (\<lambda>(x,y). h x y)"

lemma c1_c2_equiv: "StateRelMonadExample.c1 = StateRelMonadExample.c2"
  by (simp add: StateRelMonadExample.c1_def[abs_def]
      StateRelMonadExample.c2_def[abs_def] bind_assoc bind_ret_left)

definition hailstone_body :: "int \<Rightarrow> (unit,(int,int) CntOrBrk) program" where
  "hailstone_body x = choice
    (StateRelMonad.bind (test' (x \<le> 1)) (\<lambda>_. break x))
    (StateRelMonad.bind (test' (x > 1)) (\<lambda>_. choice
      (StateRelMonad.bind (test' (\<exists>k. x = 2*k)) (\<lambda>_. continue (x div 2)))
      (StateRelMonad.bind (test' (\<exists>k. x = 2*k+1)) (\<lambda>_. continue (3*x+1)))))"

lemma hailstone_Hoare:
  "Hoare (\<lambda>_. x \<ge> 1) (StateRelMonad.bind (StateRelMonadExample.hailstone_body x) continue_case) (\<lambda>y _. y \<ge> 1)"
  by (auto simp: Hoare_def hailstone_body_def StateRelMonad.bind_def StateRelMonad.ret_def
    test'_def choice_def continue_case_def continue_def break_def; presburger)

end

definition weakestpre :: "('s,'a) program \<Rightarrow> ('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> bool" where
  "weakestpre c Q = (\<lambda>s. \<forall>a t. c s a t \<longrightarrow> Q a t)"

definition valid_angelic_triple :: "('s \<Rightarrow> bool) \<Rightarrow> ('s,'a) program \<Rightarrow> ('a \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> bool" where
  "valid_angelic_triple P c Q \<longleftrightarrow> (\<forall>s. P s \<longrightarrow> (\<exists>a t. c s a t \<and> Q a t))"

lemma wp_spec:
  fixes c s1 s2 a Q
  shows "c s1 a s2 \<Longrightarrow> weakestpre c Q s1 \<Longrightarrow> Q a s2"
  by (auto simp: weakestpre_def  fun_eq_iff; blast)

lemma wp_self:
  fixes c s
  shows "weakestpre c (\<lambda>a s'. c s a s') s"
  by (auto simp: weakestpre_def  fun_eq_iff; blast)

lemma wp_Hoare:
  fixes c Q
  shows "Hoare (weakestpre c Q) c Q"
  by (auto simp: weakestpre_def Hoare_def fun_eq_iff; blast)

lemma wp_Hoare_iff:
  fixes P Q c
  shows "P \<le> weakestpre c Q \<longleftrightarrow> Hoare P c Q"
  by (auto simp: weakestpre_def Hoare_def le_fun_def le_bool_def fun_eq_iff; blast)

lemma wp_progrefine:
  fixes c1 c2 Q
  shows "c2 \<le> c1 \<Longrightarrow> weakestpre c1 Q \<le> weakestpre c2 Q"
  by (auto simp: weakestpre_def le_fun_def le_bool_def fun_eq_iff; blast)

lemma wp_progequiv:
  fixes c1 c2 Q
  shows "c2 = c1 \<Longrightarrow> weakestpre c1 Q = weakestpre c2 Q"
  by (auto simp: weakestpre_def  fun_eq_iff; blast)

lemma wp_conseq:
  fixes c Q1 Q2
  shows "Q1 \<le> Q2 \<Longrightarrow> weakestpre c Q1 \<le> weakestpre c Q2"
  by (auto simp: weakestpre_def le_fun_def le_bool_def fun_eq_iff; blast)

lemma wp_bind:
  fixes f g Q
  shows "weakestpre (StateRelMonad.bind f g) Q = weakestpre f (\<lambda>a. weakestpre (g a) Q)"
  by (auto simp: weakestpre_def StateRelMonad.bind_def fun_eq_iff; blast)

lemma wp_ret:
  fixes a Q
  shows "weakestpre (StateRelMonad.ret a) Q = Q a"
  by (auto simp: weakestpre_def StateRelMonad.ret_def fun_eq_iff; blast)

lemma wp_choice:
  fixes c1 c2 Q
  shows "weakestpre (choice c1 c2) Q = (\<lambda>s. weakestpre c1 Q s \<and> weakestpre c2 Q s)"
  by (auto simp: weakestpre_def choice_def fun_eq_iff; blast)

lemma wp_assume_coqprop:
  fixes P Q
  shows "P \<Longrightarrow> weakestpre (test' P) Q = Q ()"
  by (auto simp: weakestpre_def test'_def fun_eq_iff; blast)

lemma wp_assume:
  fixes P Q
  shows "weakestpre (test P) Q = (\<lambda>s. P s \<longrightarrow> Q () s)"
  by (auto simp: weakestpre_def test_def fun_eq_iff; blast)

lemma wp_any:
  fixes P Q
  shows "weakestpre (any P) Q = (\<lambda>s. \<forall>a. Q a s)"
  by (auto simp: weakestpre_def any_def fun_eq_iff; blast)

lemma wp_get:
  fixes Pa Q
  shows "weakestpre (get Pa) Q = (\<lambda>s. \<forall>a. Pa s a \<longrightarrow> Q a s)"
  by (auto simp: weakestpre_def get_def fun_eq_iff; blast)

lemma wp_get':
  fixes f Q
  shows "weakestpre (get' f) Q = (\<lambda>s. \<forall>a. a = f s \<longrightarrow> Q a s)"
  by (auto simp: weakestpre_def get'_def get_def fun_eq_iff; blast)

lemma wp_update:
  fixes P Q
  shows "weakestpre (update P) Q = (\<lambda>s. \<forall>t. P s t \<longrightarrow> Q () t)"
  by (auto simp: weakestpre_def update_def fun_eq_iff; blast)

lemma wp_update':
  fixes f Q
  shows "weakestpre (update' f) Q = (\<lambda>s. \<forall>t. t = f s \<longrightarrow> Q () t)"
  by (auto simp: weakestpre_def update'_def update_def fun_eq_iff; blast)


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

lemma funcspec_outside_carrier_unobservable:
  assumes "mFS_lv fs = mFS_lv gs"
    and "\<And>a v. v \<in> mFS_lv fs \<Longrightarrow> mFS_pre fs a v = mFS_pre gs a v"
    and "\<And>a v. v \<in> mFS_lv fs \<Longrightarrow> mFS_Post fs a v = mFS_Post gs a v"
  shows "monad_sat_funcspec m fs \<longleftrightarrow> monad_sat_funcspec m gs"
  using assms unfolding monad_sat_funcspec_def by simp

local_setup \<open>Monad_Methods.register_methods "StateRel"
  [("hoare_rec", "StateRelHoare.hoare_rec"),
   ("monad_law", "StateRelHoare.monad_law"),
   ("hoare_intros", "StateRelHoare.hoare_intros"),
   ("intro_state", "StateRelHoare.intro_state"),
   ("stateless_intros", "StateRelHoare.stateless_intros"),
   ("hoare_bind", "StateRelHoare.hoare_bind"),
   ("hoare_conj", "StateRelHoare.hoare_conj"),
   ("hoare_new_pre", "StateRelHoare.hoare_new_pre"),
   ("hoare_new_post", "StateRelHoare.hoare_new_post"),
   ("hoare_new_pre_post", "StateRelHoare.hoare_new_pre_post"),
   ("hoare_step", "StateRelHoare.hoare_step"),
   ("hoare_auto", "StateRelHoare.hoare_auto"),
   ("hoare_skip", "StateRelHoare.hoare_skip"),
   ("hoare_bind'", "StateRelHoare.hoare_bind'"),
   ("hoare_cons_pre", "StateRelHoare.hoare_cons_pre"),
   ("hoare_cons_post", "StateRelHoare.hoare_cons_post"),
   ("hoare_cons", "StateRelHoare.hoare_cons"),
   ("hoare_bind_cons", "StateRelHoare.hoare_bind_cons"),
   ("hoare_single_s", "StateRelHoare.hoare_single_s"),
   ("hoare_auto_s", "StateRelHoare.hoare_auto_s"),
   ("hoare_fix_nolv_auto", "StateRelHoare.hoare_fix_nolv_auto"),
   ("hoare_fix_lv_auto", "StateRelHoare.hoare_fix_lv_auto"),
   ("hoare_fix_lv_auto_conj", "StateRelHoare.hoare_fix_lv_auto_conj"),
   ("hoare_fix_lv_auto_conj'", "StateRelHoare.hoare_fix_lv_auto_conj'"),
   ("hoare_rec_nolv_auto", "StateRelHoare.hoare_rec_nolv_auto"),
   ("hoare_rec_lv_auto", "StateRelHoare.hoare_rec_lv_auto"),
   ("hoare_rec_lv_auto_conj'", "StateRelHoare.hoare_rec_lv_auto_conj'"),
   ("intro_bound", "StateRelHoare.intro_bound"),
   ("monad_equiv", "StateRelHoare.monad_equiv"),
   ("hoare_apply", "StateRelHoare.hoare_apply")]\<close>

unbundle no proper_relation_syntax

end
