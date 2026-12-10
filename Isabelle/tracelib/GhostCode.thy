theory GhostCode
  imports CommonTactics
begin

unbundle proper_relation_syntax
unbundle monad_syntax

type_synonym ('s,'g,'a) programG = "('s \<times> 'g,'a) program"

definition liftG :: "('s,'a) program \<Rightarrow> ('s,'g,'a) programG" where
  "liftG p = (\<lambda>(s1,g1) a (s2,g2). p s1 a s2 \<and> g2 = g1)"

lemma liftG_bind:
  "liftG (StateRelMonad.bind c1 c2) =
    StateRelMonad.bind (liftG c1) (\<lambda>x. liftG (c2 x))"
  unfolding liftG_def StateRelMonad.bind_def fun_eq_iff
  by (auto split: prod.splits; blast)

lemma liftG_choice:
  "liftG (choice c1 c2) = choice (liftG c1) (liftG c2)"
  unfolding liftG_def choice_def fun_eq_iff by (auto split: prod.splits)

definition Gupdate :: "('s \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool) \<Rightarrow> ('s,'g,unit) programG" where
  "Gupdate f = (\<lambda>(s1,g1) _ (s2,g2). s1 = s2 \<and> f s1 g1 g2)"

definition Gupdate_live :: "('s \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool) \<Rightarrow> bool" where
  "Gupdate_live f \<longleftrightarrow> (\<forall>s g1. \<exists>g2. f s g1 g2)"

definition Gequiv :: "('s,'a) program \<Rightarrow> ('s,'g,'a) programG \<Rightarrow> bool" where
  "Gequiv c c' \<longleftrightarrow>
    (\<forall>s1 a s2 g1. c s1 a s2 \<longleftrightarrow> (\<exists>g2. c' (s1,g1) a (s2,g2)))"

lemma Gequiv_proequiv:
  "c0 = c1 \<Longrightarrow> c0' = c1' \<Longrightarrow> Gequiv c0 c0' \<longleftrightarrow> Gequiv c1 c1'"
  by simp

lemma Gequiv_equiv_iff_Proper:
  "Proper ((=) \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) Gequiv"
  unfolding Proper_def respectful_def by simp

lemma Gequiv_liftG: "Gequiv c (liftG c)"
  unfolding Gequiv_def liftG_def by auto

lemma Gequiv_ret: "Gequiv (StateRelMonad.ret a) (StateRelMonad.ret a)"
  unfolding Gequiv_def StateRelMonad.ret_def by auto

lemma Gequiv_bind:
  assumes one: "Gequiv c1 c1'" and two: "\<And>a. Gequiv (c2 a) (c2' a)"
  shows "Gequiv (StateRelMonad.bind c1 c2) (StateRelMonad.bind c1' c2')"
  using one two unfolding Gequiv_def StateRelMonad.bind_def
  by (auto; metis)

lemma Gequiv_Gupdate:
  "Gupdate_live f \<Longrightarrow> Gequiv (StateRelMonad.ret ()) (Gupdate f)"
  unfolding Gupdate_live_def Gequiv_def Gupdate_def StateRelMonad.ret_def by auto

lemma ret_tt_l: "c = StateRelMonad.bind (StateRelMonad.ret ()) (\<lambda>_. c)"
  unfolding StateRelMonad.bind_def StateRelMonad.ret_def fun_eq_iff by auto

lemma ret_tt_r: "(c::('s,unit) program) = StateRelMonad.bind c (\<lambda>_. StateRelMonad.ret ())"
  unfolding StateRelMonad.bind_def StateRelMonad.ret_def fun_eq_iff by auto

lemma Gequiv_Gupdate_l:
  "Gequiv c c' \<Longrightarrow> Gupdate_live f \<Longrightarrow>
    Gequiv c (StateRelMonad.bind (Gupdate f) (\<lambda>_. c'))"
  using Gequiv_bind[OF Gequiv_Gupdate] ret_tt_l by metis

lemma Gequiv_Gupdate_r:
  fixes c :: "('s,unit) program"
  assumes "Gequiv c c'" "Gupdate_live f"
  shows "Gequiv c (StateRelMonad.bind c' (\<lambda>_. Gupdate f))"
  using Gequiv_bind[OF assms(1)] Gequiv_Gupdate[OF assms(2)] ret_tt_r by metis

lemma Gequiv_choice:
  "Gequiv c1 c1' \<Longrightarrow> Gequiv c2 c2' \<Longrightarrow>
    Gequiv (choice c1 c2) (choice c1' c2')"
  unfolding Gequiv_def choice_def by blast

lemma Gequiv_fix:
  assumes step: "\<And>W W' a. (\<And>a. Gequiv (W a) (W' a)) \<Longrightarrow> Gequiv (f W a) (f' W' a)"
  shows "Gequiv (function_Rec f a) (function_Rec f' a)"
proof -
  have iter: "\<And>a. Gequiv (((f ^^ n) Orderings.bot) a) (((f' ^^ n) Orderings.bot) a)" for n
  proof (induction n)
    case 0
    then show ?case unfolding Gequiv_def by simp
  next
    case (Suc n)
    then show ?case by (simp only: funpow.simps comp_apply; rule step)
  qed
  show ?thesis
    using iter unfolding Gequiv_def function_Rec_native_iff by blast
qed

lemma Gequiv_fix':
  assumes step: "\<And>W W'. Gequiv W W' \<Longrightarrow> Gequiv (f W) (f' W')"
  shows "Gequiv (program_Rec f) (program_Rec f')"
proof -
  have iter: "Gequiv ((f ^^ n) Orderings.bot) ((f' ^^ n) Orderings.bot)" for n
  proof (induction n)
    case 0
    then show ?case by (simp add: Gequiv_def)
  next
    case (Suc n)
    show ?case
      by (simp only: funpow.simps comp_apply; rule step[OF Suc.IH])
  qed
  show ?thesis using iter unfolding Gequiv_def program_Rec_native_iff by blast
qed

lemma Gequiv_get:
  assumes "\<And>s g a. P s a \<longleftrightarrow> P' (s,g) a"
  shows "Gequiv (get P) (get P')"
  using assms unfolding Gequiv_def get_def by auto

lemma Gequiv_range_iter:
  assumes "\<And>i a. Gequiv (body i a) (body' i a)"
  shows "Gequiv (range_iter lo hi body a0) (range_iter lo hi body' a0)"
  unfolding range_iter_def
  apply (rule Gequiv_fix)
  apply (rename_tac W W' ia)
  apply (case_tac ia)
  apply simp
  unfolding range_iter_f_def
  apply (simp only: split_conv)
  apply (rule Gequiv_choice)
   apply (rule Gequiv_bind)
    apply (simp add: Gequiv_def test'_def)
   apply (rule Gequiv_bind)
    apply (rule assms)
   apply assumption
  apply (rule Gequiv_bind)
   apply (simp add: Gequiv_def test'_def)
  apply (rule Gequiv_ret)
  done

lemma liftG_assume_equiv:
  "liftG (test P) = test (\<lambda>(s,g). P s)"
  unfolding liftG_def test_def fun_eq_iff by (auto split: prod.splits)

lemma liftG_assume'_equiv:
  "liftG (test' P) = test' P"
  unfolding liftG_def test'_def fun_eq_iff by (auto split: prod.splits)

lemma assume_not_let:
  "test (\<lambda>x. \<not> (case x of (s,g) \<Rightarrow> P s)) = test (\<lambda>(s,g). \<not> P s)"
  unfolding test_def fun_eq_iff by (auto split: prod.splits)

lemma Gequiv_while:
  assumes "Gequiv c c'"
  shows "Gequiv (whileP P c) (whileP (\<lambda>(s,g). P s) c')"
  unfolding whileP_def
  apply (rule Gequiv_fix')
  unfolding whileP_f_def
  apply (rule Gequiv_choice)
   apply (rule Gequiv_bind)
    apply (subst liftG_assume_equiv[symmetric]; rule Gequiv_liftG)
   apply (rule Gequiv_bind[OF assms])
   apply assumption
  apply (rule Gequiv_bind)
   apply (simp add: Gequiv_def test_def)
  apply (rule Gequiv_ret)
  done

lemma Gequiv_repeat_break:
  assumes "\<And>a. Gequiv (c a) (c' a)"
  shows "Gequiv (repeat_break c a) (repeat_break c' a)"
  unfolding repeat_break_def
  apply (rule Gequiv_fix)
  unfolding repeat_break_f_def
  apply (rule Gequiv_bind[OF assms])
  subgoal for W W' a x
    by (cases x) (auto intro: Gequiv_ret)
  done

lemma Gequiv_forset:
  assumes "\<And>a. Gequiv (c a) (c' a)"
  shows "Gequiv (forset s c) (forset s c')"
  unfolding forset_def
  apply (rule Gequiv_fix)
  unfolding forset_f_def
  apply (rule Gequiv_choice)
   apply (rule Gequiv_bind)
    apply (rule Gequiv_get; simp)
   apply (rule Gequiv_bind[OF assms])
   apply assumption
  apply (rule Gequiv_bind)
   apply (simp add: Gequiv_def test'_def)
  apply (rule Gequiv_ret)
  done

lemma Hoare_toG:
  "Gequiv c c' \<Longrightarrow> Hoare P c Q \<Longrightarrow>
    (\<And>s g. P' (s,g) \<Longrightarrow> P s) \<Longrightarrow>
    Hoare P' c' (\<lambda>a (s,g). Q a s)"
  unfolding Gequiv_def Hoare_def by (auto; blast)

lemma Hoare_fromG:
  "Gequiv c c' \<Longrightarrow> Hoare P' c' (\<lambda>a (s,g). Q a s) \<Longrightarrow>
    (\<And>s. P s \<Longrightarrow> \<exists>g. P' (s,g)) \<Longrightarrow> Hoare P c Q"
  unfolding Gequiv_def Hoare_def by (auto; metis)

lemma Hoare_liftG:
  "(\<And>g. Hoare (P g) c (Q g)) \<Longrightarrow>
    Hoare (\<lambda>(s,g). P g s) (liftG c) (\<lambda>a (s,g). Q g a s)"
  unfolding Hoare_def liftG_def by auto

lemma Hoare_liftG':
  "(\<And>g. Hoare (\<lambda>s. P (s,g)) c (\<lambda>a s. Q a (s,g))) \<Longrightarrow> Hoare P (liftG c) Q"
  unfolding Hoare_def liftG_def by auto

lemma Hoare_liftG_s:
  "Hoare (\<lambda>s. s = s0) c P \<Longrightarrow>
    Hoare (\<lambda>x. x = (s0,g0)) (liftG c) (\<lambda>a x. \<exists>s1. x = (s1,g0) \<and> P a s1)"
  unfolding Hoare_def liftG_def by auto

lemma Hoare_Gupdate:
  "Hoare P (Gupdate f) (\<lambda>_ (s,g'). \<exists>g. P (s,g) \<and> f s g g')"
  unfolding Hoare_def Gupdate_def by auto

lemma Hoare_Gupdate_s:
  "\<forall>P::'s \<Rightarrow> bool. \<forall>f::'s \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool. \<forall>s0 g0.
    Hoare (\<lambda>x. x = (s0,g0)) (Gupdate f) (\<lambda>_ x. \<exists>g1. x = (s0,g1) \<and> f s0 g0 g1)"
  unfolding Hoare_def Gupdate_def by auto

definition keepG :: "('g \<Rightarrow> bool) \<Rightarrow> ('s,'g,'a) programG \<Rightarrow> bool" where
  "keepG P c \<longleftrightarrow> Hoare (\<lambda>(s,g). P g) c (\<lambda>_ (s,g). P g)"

lemma Hoare_liftG_keepG:
  "Hoare (\<lambda>(s,g). P g) (liftG c) (\<lambda>_ (s,g). P g)"
  unfolding Hoare_def liftG_def by auto

lemma source_pair_state_intro:
  assumes H: "\<And>s g. P (s,g) \<Longrightarrow> Hoare (\<lambda>x. x=(s,g)) c Q"
  shows "Hoare P (c::('s\<times>'g,'a) program) Q"
proof (rule StateRelHoare.Hoare_state_intro)
  fix st assume P: "P st"
  obtain s g where st: "st=(s,g)" by (cases st) auto
  show "Hoare (\<lambda>x. x=st) c Q" using H P st by blast
qed

method intro_state_pair = (rule source_pair_state_intro)

lemma source_Hoare_lift_bind:
  assumes first: "Hoare (\<lambda>s. s=s0) c R"
    and second: "\<And>a s1. R a s1 \<Longrightarrow> Hoare (\<lambda>x. x=(s1,g0)) (f a) Q"
  shows "Hoare (\<lambda>x. x=(s0,g0)) (StateRelMonad.bind (liftG c) f) Q"
  using first second unfolding Hoare_def StateRelMonad.bind_def liftG_def by (auto; blast)

method_setup source_ghost_unfold = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms StateRelBasic.continue_def StateRelBasic.break_def
    StateRelBasic.If_def StateRelBasic.if_else_def StateRelBasic.dictionary_bind_evaluation
    StateRelBasic.dictionary_ret_evaluation}))
\<close> "Expand source ghost-equivalence macros and selected dictionary projections"

method_setup source_ghost_cases = \<open>
  Scan.succeed (fn ctxt => Method.SIMPLE_METHOD'
    (Subgoal.FOCUS (fn {context,concl,...} =>
      let
        val (head,args) = strip_comb (HOLogic.dest_Trueprop (Thm.term_of concl));
        val _ = if fst (dest_Const head) = @{const_name Gequiv} andalso length args=2 then () else raise Match;
        val (case_head,case_args) = strip_comb (hd args);
        val (sugar,scrutinee) = if fst (dest_Const case_head) = @{const_name HOL.If}
          then (the (Ctr_Sugar.ctr_sugar_of context @{type_name bool}), hd case_args)
          else let val sugar = the (Ctr_Sugar.ctr_sugar_of_case context (fst (dest_Const case_head)))
            in (sugar, nth case_args (length (#ctrs sugar))) end;
      in Monad_Methods.case_scrutinee_tac context sugar scrutinee
        THEN ALLGOALS (CONVERSION (Conv.concl_conv ~1
          (Raw_Simplifier.rewrite context false (Monad_Methods.meta_rules context @{thms if_True if_False}))))
      end handle Match => no_tac | Option.Option => no_tac | TERM _ => no_tac | Subscript => no_tac) ctxt))
\<close> "Destruct only the first program's head match, in constructor order"

method_setup source_ghost_dictionary = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms StateRelBasic.dictionary_bind_evaluation[symmetric]
    StateRelBasic.dictionary_ret_evaluation[symmetric]}))
\<close> "Expose the selected StateRel dictionary notation for native Hoare automation"

method_setup source_ghost_first = \<open>
  Scan.succeed (fn ctxt => Method.SIMPLE_METHOD'
    (SELECT_GOAL (DETERM
      (resolve_tac ctxt @{thms Hoare_get_s Hoare_get' Hoare_update_s Hoare_update' Hoare_any} 1
       ORELSE NO_CONTEXT_TACTIC ctxt
         (Method.method_cmd ctxt (Token.make_src (@{method StateRelHoare.hoare_auto_s}, Position.none) []) ctxt [])))))
\<close> "Commit the first successful source specification before processing its continuation"

method hoare_auto_G =
  (source_ghost_unfold,
   ((match conclusion in "Hoare _ (StateRelMonad.bind (StateRelMonad.bind _ _) _) _" \<Rightarrow>
      \<open>subst StateRelBasic.bind_assoc, (hoare_auto_G?)\<close>)
   | (match conclusion in "Hoare _ (StateRelMonad.bind (choice _ _) _) _" \<Rightarrow>
      \<open>subst StateRelBasic.bind_choice_equiv, (hoare_auto_G?)\<close>)
   | (match conclusion in "Hoare _ (StateRelMonad.bind (StateRelMonad.ret _) _) _" \<Rightarrow>
      \<open>subst StateRelBasic.bind_ret_left, (hoare_auto_G?)\<close>)
   | (match conclusion in "Hoare _ (StateRelMonad.bind (liftG _) _) _" \<Rightarrow>
      \<open>rule source_Hoare_lift_bind,
        (source_ghost_dictionary, source_ghost_first)[1],
        (hypsubst?, (hoare_auto_G?))?\<close>)
   | (match conclusion in "Hoare _ (choice _ _) _" \<Rightarrow>
      \<open>rule Hoare_choice; (hoare_auto_G?)\<close>)
   | (match conclusion in "Hoare _ (StateRelMonad.ret _) _" \<Rightarrow>
      \<open>rule Hoare_ret'\<close>)
   | (match conclusion in "Hoare _ (liftG _) _" \<Rightarrow>
      \<open>StateRelHoare.hoare_cons_post Hoare_liftG_s,
         simp, source_ghost_dictionary, hoare_auto_s_disj\<close>)); Monad.source_auto)

method Gequiv_auto =
  (source_ghost_unfold,
   ((match conclusion in "Gequiv _ (StateRelMonad.bind (Gupdate _) (\<lambda>_. _))" \<Rightarrow>
      \<open>rule Gequiv_Gupdate_l, (Gequiv_auto?)\<close>)
   | (match conclusion in "Gequiv _ (StateRelMonad.bind _ (\<lambda>_. Gupdate _))" \<Rightarrow>
      \<open>rule Gequiv_Gupdate_r, (Gequiv_auto?)\<close>)
   | (match conclusion in "Gequiv (StateRelMonad.bind _ _) (StateRelMonad.bind _ _)" \<Rightarrow>
      \<open>rule Gequiv_bind; (Gequiv_auto?)\<close>)
   | (match conclusion in "Gequiv (StateRelBasic.choice _ _) (StateRelBasic.choice _ _)" \<Rightarrow>
      \<open>rule Gequiv_choice; (Gequiv_auto?)\<close>)
   | (match conclusion in "Gequiv (StateRelBasic.function_Rec _ _) (StateRelBasic.function_Rec _ _)" \<Rightarrow>
      \<open>rule Gequiv_fix; (Gequiv_auto?)\<close>)
   | (match conclusion in "Gequiv (StateRelBasic.program_Rec _) (StateRelBasic.program_Rec _)" \<Rightarrow>
      \<open>rule Gequiv_fix'; (Gequiv_auto?)\<close>)
   | (match conclusion in "Gequiv (StateRelBasic.whileP _ _) (StateRelBasic.whileP _ _)" \<Rightarrow>
      \<open>rule Gequiv_while; (Gequiv_auto?)\<close>)
   | (match conclusion in "Gequiv (StateRelBasic.repeat_break _ _) (StateRelBasic.repeat_break _ _)" \<Rightarrow>
      \<open>rule Gequiv_repeat_break; (Gequiv_auto?)\<close>)
   | (match conclusion in "Gequiv (StateRelBasic.forset _ _) (StateRelBasic.forset _ _)" \<Rightarrow>
      \<open>rule Gequiv_forset; (Gequiv_auto?)\<close>)
   | (match conclusion in "Gequiv c (liftG c)" for c \<Rightarrow> \<open>rule Gequiv_liftG\<close>)
   | (match conclusion in "Gequiv (StateRelMonad.ret _) (StateRelMonad.ret _)" \<Rightarrow> \<open>rule Gequiv_ret\<close>)
   | (source_ghost_cases; (Gequiv_auto?))
   | (match conclusion in "Gequiv (StateRelBasic.test _) (StateRelBasic.test _)" \<Rightarrow>
      \<open>(subst assume_not_let)?, (subst liftG_assume_equiv[symmetric])?, rule Gequiv_liftG\<close>)
   | (match conclusion in "Gequiv (StateRelBasic.test' _) (StateRelBasic.test' _)" \<Rightarrow>
      \<open>(subst liftG_assume'_equiv[symmetric])?, rule Gequiv_liftG\<close>)
   | (match conclusion in "Gequiv _ _" \<Rightarrow> \<open>Monad.source_auto\<close>)))

bundle ghost_syntax
begin
notation liftG ("\<up> _" [1000] 999)
end

end
