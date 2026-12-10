theory SetHoare
  imports SetBasic
begin

unbundle proper_relation_syntax

definition Hoare :: "'a program \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> bool" where
  "Hoare c P \<longleftrightarrow> (\<forall>a. c a \<longrightarrow> P a)"
theorem Hoare_bind:
  "Hoare f P \<Longrightarrow> (\<And>a. P a \<Longrightarrow> Hoare (g a) Q) \<Longrightarrow> Hoare (SetMonad.bind f g) Q"
  by (auto simp: Hoare_def SetMonad.bind_def)
theorem Hoare_ret: "P a \<Longrightarrow> Hoare (SetMonad.ret a) P"
  by (simp add: Hoare_def SetMonad.ret_def)
theorem Hoare_conseq:
  "(\<And>a. P a \<Longrightarrow> Q a) \<Longrightarrow> Hoare f P \<Longrightarrow> Hoare f Q"
  by (auto simp: Hoare_def)
theorem Hoare_conj:
  "Hoare f P \<Longrightarrow> Hoare f Q \<Longrightarrow> Hoare f (\<lambda>a. P a \<and> Q a)"
  by (auto simp: Hoare_def)
theorem Hoare_choice:
  "Hoare f P \<Longrightarrow> Hoare g P \<Longrightarrow> Hoare (choice f g) P"
  by (auto simp: Hoare_def choice_def)
theorem Hoare_assume: "Hoare (test Q) (\<lambda>_. Q)"
  by (simp add: Hoare_def test_def)
theorem Hoare_assume_bind:
  "(P \<Longrightarrow> Hoare f Q) \<Longrightarrow> Hoare (SetMonad.bind (test P) (\<lambda>_. f)) Q"
  by (auto simp: Hoare_def SetMonad.bind_def test_def)
theorem Hoare_any: "Hoare (any TYPE('a)) (\<lambda>_. True)"
  by (simp add: Hoare_def)
theorem Hoare_any_bind:
  "(\<And>a. Hoare (f a) P) \<Longrightarrow> Hoare (SetMonad.bind (any TYPE('a)) f) P"
  by (auto simp: Hoare_def SetMonad.bind_def any_def)
definition continue_case :: "('a,'b) CntOrBrk \<Rightarrow> 'a program" where
  "continue_case x = (case x of by_continue a \<Rightarrow> SetMonad.ret a | by_break _ \<Rightarrow> (\<lambda>_. False))"
definition break_case :: "('a,'b) CntOrBrk \<Rightarrow> 'b program" where
  "break_case x = (case x of by_continue _ \<Rightarrow> (\<lambda>_. False) | by_break b \<Rightarrow> SetMonad.ret b)"
lemma Hoare_sum:
  assumes cont: "Hoare (SetMonad.bind c continue_case) Q" and brk: "Hoare (SetMonad.bind c break_case) R"
  shows "Hoare c (\<lambda>x. case x of by_continue a \<Rightarrow> Q a | by_break b \<Rightarrow> R b)"
  unfolding Hoare_def
proof (intro allI impI)
  fix x assume cx: "c x"
  show "case x of by_continue a \<Rightarrow> Q a | by_break b \<Rightarrow> R b"
  proof (cases x)
    case (by_continue a)
    have "SetMonad.bind c continue_case a" using cx by_continue
      by (auto simp: SetMonad.bind_def SetMonad.ret_def continue_case_def)
    then show ?thesis using cont by_continue unfolding Hoare_def by auto
  next
    case (by_break b)
    have "SetMonad.bind c break_case b" using cx by_break
      by (auto simp: SetMonad.bind_def SetMonad.ret_def break_case_def)
    then show ?thesis using brk by_break unfolding Hoare_def by auto
  qed
qed
lemma Hoare_empty: "Hoare (\<lambda>_. False) P" by (simp add: Hoare_def)
lemma Hoare_equiv_iff_Proper: "Proper ((=) \<Rightarrow>\<^sub>r (=) \<Rightarrow>\<^sub>r (=)) Hoare"
  by (simp add: Proper_def respectful_def)
lemma Hoare_equiv_iff: "f = g \<Longrightarrow> Hoare f P \<longleftrightarrow> Hoare g P" by simp

method_setup hoare_bind = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (fn i => resolve_tac ctxt [@{thm Hoare_bind}] i THEN resolve_tac ctxt [first] i))
\<close> "Apply a supplied Set specification to the first bind component"
method_setup hoare_conj = \<open>
  Scan.succeed (fn ctxt =>
    let fun split i st = (resolve_tac ctxt [@{thm Hoare_conj}] i THEN TRY (split (i+1))) st
    in Method.SIMPLE_METHOD' split end)
\<close> "Split a Set conjunctive postcondition along its right spine"
method_setup source_set_macros = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms SetBasic.continue_def SetBasic.break_def continue_case_def break_case_def}))
\<close> "Unfold Set loop-control macros in the current goal"
method_setup source_set_assoc = \<open>
  Scan.succeed (Monad_Methods.loop_method @{thms SetBasic.bind_assoc} NONE)
\<close> "Rewrite one Set bind associativity occurrence"
method_setup source_set_choice = \<open>
  Scan.succeed (Monad_Methods.loop_method @{thms SetBasic.bind_choice_equiv} NONE)
\<close> "Rewrite one Set choice-bind occurrence"
method_setup source_set_return = \<open>
  Scan.succeed (Monad_Methods.loop_method @{thms SetBasic.bind_ret_l} NONE)
\<close> "Rewrite one Set return-bind occurrence"
method_setup source_set_cases = \<open>
  Scan.succeed (fn ctxt => Method.SIMPLE_METHOD' (Subgoal.FOCUS (fn {context, concl, ...} =>
    let val (head, args) = strip_comb (HOLogic.dest_Trueprop (Thm.term_of concl));
        val _ = if fst (dest_Const head) = @{const_name Hoare} andalso length args = 2 then () else raise Match;
        val (c, xs) = strip_comb (hd args);
        val sugar = the (Ctr_Sugar.ctr_sugar_of_case context (fst (dest_Const c)));
        val scrutinee = nth xs (length (#ctrs sugar));
    in Monad_Methods.case_scrutinee_tac context sugar scrutinee end
    handle Match => no_tac | Option.Option => no_tac | TERM _ => no_tac | Subscript => no_tac) ctxt))
\<close> "Destruct only the scrutinee at the head of a Set Hoare program"

method hoare_step =
  (source_set_macros,
   ((match conclusion in "Hoare (SetMonad.bind (SetMonad.bind _ _) _) _" \<Rightarrow>
       \<open>source_set_assoc, (hoare_step?)\<close>) |
    (match conclusion in "Hoare (SetMonad.bind (choice _ _) _) _" \<Rightarrow>
       \<open>source_set_choice, (hoare_step?)\<close>) |
    (match conclusion in "Hoare (SetMonad.bind (SetMonad.ret _) _) _" \<Rightarrow> \<open>source_set_return\<close>) |
    (rule Hoare_any_bind) | (rule Hoare_assume_bind) | (rule Hoare_choice) | (rule Hoare_ret) |
    (source_set_cases; hoare_step) | (rule Hoare_empty)); source_auto)
method hoare_auto =
  (source_set_macros,
   ((match conclusion in "Hoare (SetMonad.bind (SetMonad.bind _ _) _) _" \<Rightarrow>
       \<open>source_set_assoc, (hoare_auto?)\<close>) |
    (match conclusion in "Hoare (SetMonad.bind (choice _ _) _) _" \<Rightarrow>
       \<open>source_set_choice, (hoare_auto?)\<close>) |
    (match conclusion in "Hoare (SetMonad.bind (SetMonad.ret _) _) _" \<Rightarrow>
       \<open>source_set_return, (hoare_auto?)\<close>) |
    (rule Hoare_any_bind; (hoare_auto?)) | (rule Hoare_assume_bind; (hoare_auto?)) |
    (rule Hoare_choice; (hoare_auto?)) | (rule Hoare_ret) |
    (source_set_cases; (hoare_auto?)) | (rule Hoare_empty)); source_auto)
method_setup monad_law = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms SetBasic.bind_assoc SetBasic.bind_ret_l SetBasic.bind_ret_r}))
\<close> "Normalize Set monad laws without closing the residual goal"
method intro_bound = (rule ext)+
method monad_equiv =
  ((monad_law, (solves \<open>source_auto\<close> |
    (rule SetBasic.bind_congr[proper_rule_full]; ((intro_bound?, monad_equiv)?))))?)

lemma set_hoare_transfer:
  "f = g \<Longrightarrow> Hoare g P \<Longrightarrow> Hoare f P" by simp
method_setup hoare_apply = \<open>
  Attrib.thm >> (fn first => fn ctxt => Method.SIMPLE_METHOD'
    (fn i => resolve_tac ctxt [@{thm set_hoare_transfer}] i THEN resolve_tac ctxt [first] (i+1)
      THEN ALLGOALS (Monad_Methods.source_tauto_tac ctxt)
      THEN SELECT_GOAL (NO_CONTEXT_TACTIC ctxt (Method.method_cmd ctxt
        (Token.make_src (@{method monad_equiv}, Position.none) []) ctxt [])) i))
\<close> "Apply a Set specification modulo a visible program equivalence obligation"

theorem Hoare_fix:
  assumes step: "\<And>W a. (\<And>a. P a \<Longrightarrow> Hoare (W a) (Q a)) \<Longrightarrow> P a \<Longrightarrow> Hoare (F W a) (Q a)"
    and initial: "P a"
  shows "Hoare (SetsFixedpoints_Operations.Lfix Orderings.bot (\<lambda>T. SUP n. T n) F a) (Q a)"
proof -
  have I: "\<forall>a. P a \<longrightarrow> Hoare (((F ^^ n) Orderings.bot) a) (Q a)" for n
  proof (induction n)
    case 0 show ?case by (simp add: Hoare_def)
  next
    case (Suc n)
    show ?case
    proof (intro allI impI)
      fix a assume Pa: "P a"
      have "Hoare (F ((F ^^ n) Orderings.bot) a) (Q a)"
        by (rule step) (use Suc.IH Pa in \<open>auto simp: bot_fun_def bot_bool_def\<close>)
      then show "Hoare (((F ^^ Suc n) Orderings.bot) a) (Q a)" by (simp add: funpow_Suc_right)
    qed
  qed
  show ?thesis using I initial
    by (auto simp: Lfix_data_equation Hoare_def SUP_apply)
qed
theorem Hoare_fix':
  fixes F :: "('a \<Rightarrow> 'b program) \<Rightarrow> 'a \<Rightarrow> 'b program"
  assumes step: "\<And>W a. (\<And>a. P a \<Longrightarrow> Hoare (W a) Q) \<Longrightarrow> P a \<Longrightarrow> Hoare (F W a) Q"
    and initial: "P a"
  shows "Hoare (SetsFixedpoints_Operations.Lfix Orderings.bot (\<lambda>T. SUP n. T n) F a) Q"
proof -
  have result: "Hoare (SetsFixedpoints_Operations.Lfix Orderings.bot (\<lambda>T. SUP n. T n) F a) ((\<lambda>_. Q) a)"
  proof (rule SetHoare.Hoare_fix[where P=P])
    fix W x
    assume inv: "\<And>x. P x \<Longrightarrow> Hoare (W x) ((\<lambda>_. Q) x)" and Px: "P x"
    show "Hoare (F W x) ((\<lambda>_. Q) x)" by (rule step[OF inv Px])
  next
    show "P a" by (rule initial)
  qed
  show ?thesis using result by simp
qed
theorem Hoare_Rec:
  fixes F :: "('a \<Rightarrow> 'b program) \<Rightarrow> 'a \<Rightarrow> 'b program"
  assumes step: "\<And>W a. (\<And>a. P a \<Longrightarrow> Hoare (W a) (Q a)) \<Longrightarrow> P a \<Longrightarrow> Hoare (F W a) (Q a)"
    and initial: "P a"
  shows "Hoare (function_Rec F a) (Q a)"
  unfolding SetsFixedpoints_Operations.Rec_def
  by (rule SetHoare.Hoare_fix[where P=P and Q=Q]) (rule step, assumption, assumption, rule initial)

method_setup hoare_rec = \<open>
  Args.term -- Args.term >> (fn (P,Q) =>
    Monad_Methods.instantiate_rule @{thm Hoare_Rec} [("P", P), ("Q", Q)])
\<close> "Apply Set recursion with explicitly supplied invariant and result predicate"

theorem Hoare_repeat_break':
  assumes body: "\<And>a. P a \<Longrightarrow> Hoare (body a) (\<lambda>x. case x of by_continue a \<Rightarrow> P a | by_break b \<Rightarrow> Q b)"
  shows "P a \<Longrightarrow> Hoare (repeat_break body a) Q"
  unfolding repeat_break_def
proof (rule Hoare_Rec[where P=P and Q="\<lambda>_. Q"])
  fix W a assume inv: "\<And>a. P a \<Longrightarrow> Hoare (W a) Q" and Pa: "P a"
  show "Hoare (repeat_break_f body W a) Q"
    unfolding repeat_break_f_def
    apply (rule Hoare_bind[OF body[OF Pa]])
    subgoal for x using inv by (cases x) (auto intro: Hoare_ret)
    done
qed

theorem Hoare_range_iter:
  assumes bound: "lo \<le> hi"
    and body: "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow> P i a \<Longrightarrow> Hoare (f i a) (P (i+1))"
  shows "P lo a \<Longrightarrow> Hoare (range_iter lo hi f a) (P hi)"
  unfolding range_iter_def
proof (rule Hoare_Rec[where P="\<lambda>(i,a). P i a \<and> lo \<le> i \<and> i \<le> hi" and Q="\<lambda>_. P hi"])
  fix W p assume inv: "\<And>p. (case p of (i,a) \<Rightarrow> P i a \<and> lo \<le> i \<and> i \<le> hi) \<Longrightarrow> Hoare (W p) (P hi)"
    and initial: "case p of (i,a) \<Rightarrow> P i a \<and> lo \<le> i \<and> i \<le> hi"
  obtain i a where p: "p=(i,a)" by (cases p) auto
  have Pa: "P i a" and ib: "lo \<le> i" "i \<le> hi" using initial p by auto
  have loop_step: "Hoare (SetMonad.bind (f i a) (\<lambda>a'. W (i+1,a'))) (P hi)" if "i < hi"
    apply (rule Hoare_bind[OF body[of i a]])
    using ib Pa that apply auto[2]
    subgoal for a' by (rule inv) (use ib that in auto)
    done
  show "Hoare (range_iter_f hi f W p) (P hi)"
    unfolding p range_iter_f_def
    apply simp
    apply (rule Hoare_choice)
     apply (rule Hoare_assume_bind)
     using loop_step apply simp
    apply (rule Hoare_assume_bind; rule Hoare_ret)
    using ib Pa by auto
next
  assume "P lo a"
  then show "case (lo,a) of (i,a) \<Rightarrow> P i a \<and> lo \<le> i \<and> i \<le> hi" using bound by simp
qed

theorem Hoare_range_iter_break':
  assumes bound: "lo \<le> hi"
    and body: "\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow> P i a \<Longrightarrow>
      Hoare (f i a) (\<lambda>res. case res of by_continue a \<Rightarrow> P (i+1) a | by_break b \<Rightarrow> Q b)"
  shows "P lo a \<Longrightarrow> Hoare (range_iter_break lo hi f a)
    (\<lambda>res. case res of by_continue a \<Rightarrow> P hi a | by_break b \<Rightarrow> Q b)"
  unfolding range_iter_break_def
proof (rule Hoare_Rec[where P="\<lambda>(i,a). P i a \<and> lo \<le> i \<and> i \<le> hi"
    and Q="\<lambda>_. \<lambda>res. case res of by_continue a \<Rightarrow> P hi a | by_break b \<Rightarrow> Q b"])
  fix W p assume inv: "\<And>p. (case p of (i,a) \<Rightarrow> P i a \<and> lo \<le> i \<and> i \<le> hi) \<Longrightarrow>
    Hoare (W p) (\<lambda>res. case res of by_continue a \<Rightarrow> P hi a | by_break b \<Rightarrow> Q b)"
    and initial: "case p of (i,a) \<Rightarrow> P i a \<and> lo \<le> i \<and> i \<le> hi"
  obtain i a where p: "p=(i,a)" by (cases p) auto
  have Pa: "P i a" and ib: "lo \<le> i" "i \<le> hi" using initial p by auto
  show "Hoare (range_iter_break_f hi f W p) (\<lambda>res. case res of by_continue a \<Rightarrow> P hi a | by_break b \<Rightarrow> Q b)"
    unfolding p range_iter_break_f_def
    apply simp
    apply (rule Hoare_choice)
     apply (rule Hoare_assume_bind)
     apply (rule Hoare_bind[OF body[of i a]])
    using ib Pa apply auto[2]
    subgoal premises pr for res
    proof (cases res)
      case (by_continue a')
      have Pa': "P (Suc i) a'" using pr by_continue by simp
      have result: "Hoare (W (Suc i,a')) (\<lambda>res. case res of by_continue a \<Rightarrow> P hi a | by_break b \<Rightarrow> Q b)"
        by (rule inv) (use Pa' ib pr in auto)
      show ?thesis using result by (simp add: by_continue)
    next
      case (by_break b)
      then show ?thesis using pr by (auto simp: SetBasic.break_def Hoare_def SetMonad.ret_def)
    qed
    apply (rule Hoare_assume_bind)
    unfolding continue_def
    apply (rule Hoare_ret)
    using ib Pa by auto
next
  assume "P lo a"
  then show "case (lo,a) of (i,a) \<Rightarrow> P i a \<and> lo \<le> i \<and> i \<le> hi" using bound by simp
qed

theorem Hoare_repeat_break:
  "(\<And>a. P a \<Longrightarrow> Hoare (SetMonad.bind (body a) continue_case) P) \<Longrightarrow>
    (\<And>a. P a \<Longrightarrow> Hoare (SetMonad.bind (body a) break_case) Q) \<Longrightarrow>
    P a \<Longrightarrow> Hoare (repeat_break body a) Q"
  by (rule Hoare_repeat_break'[where P=P and Q=Q]) (auto intro: Hoare_sum)
theorem Hoare_range_iter_break:
  "lo \<le> hi \<Longrightarrow>
    (\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow> P i a \<Longrightarrow> Hoare (SetMonad.bind (f i a) continue_case) (P (i+1))) \<Longrightarrow>
    (\<And>i a. lo \<le> i \<and> i < hi \<Longrightarrow> P i a \<Longrightarrow> Hoare (SetMonad.bind (f i a) break_case) Q) \<Longrightarrow>
    P lo a \<Longrightarrow> Hoare (range_iter_break lo hi f a)
      (\<lambda>res. case res of by_continue a \<Rightarrow> P hi a | by_break b \<Rightarrow> Q b)"
  by (rule Hoare_range_iter_break'[where P=P and Q=Q]) (auto intro: Hoare_sum)

lemma Hoare_list_iter:
  assumes step: "\<And>b l' a. P l' b \<Longrightarrow> Hoare (f a b) (P (l' @ [a]))"
  shows "P [] b \<Longrightarrow> Hoare (list_iter f l b) (P l)"
proof -
  have general: "P prefix b \<Longrightarrow> Hoare (list_iter f l b) (P (prefix @ l))" for l b prefix
  proof (induction l arbitrary: b prefix)
    case Nil then show ?case by (simp add: Hoare_ret)
  next
    case (Cons a l)
    show ?case
      apply simp
      apply (rule Hoare_bind[OF step[OF Cons.prems]])
      subgoal premises pre for b'
      proof -
        have "Hoare (list_iter f l b') (P ((prefix @ [a]) @ l))"
          by (rule Cons.IH) (rule pre)
        then show ?thesis by (simp add: append_assoc)
      qed
      done
  qed
  assume "P [] b"
  then show ?thesis using general[where prefix="[]" and b=b and l=l] by simp
qed

unbundle no proper_relation_syntax

end
