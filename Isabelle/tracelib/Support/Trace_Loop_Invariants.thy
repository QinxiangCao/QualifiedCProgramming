theory Trace_Loop_Invariants
  imports TraceBasic TraceLogic
begin

unbundle trace_syntax

lemma state_trace_have_set:
  "tr \<Turnstile>\<^sub>S haveS (S\<up> P) \<longleftrightarrow> (\<exists>x\<in>set tr. P x)"
proof (induction tr)
  case Nil show ?case by (simp add: not_nil_haveS)
next
  case (Cons x xs)
  have step: "x#xs \<Turnstile>\<^sub>S haveS (S\<up> P) \<longleftrightarrow>
    P x \<or> (xs \<Turnstile>\<^sub>S haveS (S\<up> P))"
    using app_haveS_atom[of P "[x]" xs] by (simp add: singleton_haveS_atom)
  show ?case using Cons.IH step by auto
qed

lemma snapshot_iteration_invariant:
  assumes initial: "\<And>s. P s \<Longrightarrow> R s [s]"
    and advance: "\<And>s tr s'. cond s \<Longrightarrow> R s tr \<Longrightarrow> body s () s' \<Longrightarrow> R s' (tr@[s'])"
  shows "Hoare (\<lambda>st. P (fst st) \<and> snd st=[])
    (StateRelMonad.bind trackS (\<lambda>_. whileP (\<lambda>st. cond (fst st))
      (StateRelMonad.bind (liftG body) (\<lambda>_. trackS))))
    (\<lambda>_ st. R (fst st) (snd st) \<and> \<not>cond (fst st))"
proof -
  let ?I = "\<lambda>st. R (fst st) (snd st)"
  have init: "Hoare (\<lambda>st. P (fst st) \<and> snd st=[]) trackS (\<lambda>_. ?I)"
    unfolding Hoare_def trackS_def Gupdate_def trackS_f_def
    by (auto split: prod.splits intro: initial)
  have step: "Hoare (\<lambda>st. cond (fst st) \<and> ?I st)
    (StateRelMonad.bind (liftG body) (\<lambda>_. trackS)) (\<lambda>_. ?I)"
    unfolding Hoare_def StateRelMonad.bind_def liftG_def trackS_def Gupdate_def trackS_f_def
    by (auto split: prod.splits intro: advance)
  have loop: "Hoare ?I (whileP (\<lambda>st. cond (fst st)) (StateRelMonad.bind (liftG body) (\<lambda>_.trackS)))
    (\<lambda>_ st. ?I st \<and> \<not>cond (fst st))"
    by (rule Hoare_whileP[OF step])
  show ?thesis by (rule Hoare_bind[OF init loop])
qed

unbundle no trace_syntax

end
