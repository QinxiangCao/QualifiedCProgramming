theory TraceRecurErr
  imports TraceBasicErr TraceLogic CommonTacticsErr
begin

unbundle trace_syntax

datatype (plugins del: "quickcheck") 'a Tag = In 'a | Out 'a

locale TraceRecurErr_Operations =
  fixes f :: "('a \<Rightarrow> ('s,'a Tag,unit) programT) \<Rightarrow> 'a \<Rightarrow> ('s,'a Tag,unit) programT"
begin

definition keep_trace_inv :: bool where
  "keep_trace_inv \<longleftrightarrow> (\<forall>W P. (\<forall>a. keepG P (W a)) \<longrightarrow> (\<forall>a. keepG P (f W a)))"

definition trace_call_f :: "('a \<Rightarrow> ('s,'a Tag,unit) programT) \<Rightarrow> 'a \<Rightarrow> ('s,'a Tag,unit) programT" where
  "trace_call_f W a = MonadErr.bind (track (In a))
    (\<lambda>_. MonadErr.bind (f W a) (\<lambda>_. track (Out a)))"

definition trace_call :: "'a \<Rightarrow> ('s,'a Tag,unit) programT" where
  "trace_call = function_Rec trace_call_f"

end

locale TraceCall = TraceRecurErr_Operations f
  for f :: "('a \<Rightarrow> ('s,'a Tag,unit) programT) \<Rightarrow> 'a \<Rightarrow> ('s,'a Tag,unit) programT" +
  fixes origin_prog :: "'a \<Rightarrow> ('s,unit) program"
  assumes trace_inv_f: keep_trace_inv
    and call_Gequiv: "\<And>a. Gequiv (origin_prog a) (trace_call a)"
begin

context
  fixes P Q :: "'a \<Rightarrow> 's \<Rightarrow> bool"
  assumes Hp: "\<And>a. Hoare (P a) (origin_prog a) (\<lambda>_. Q a)"
begin

lemma trace_call_Hp:
  "Hoare (\<lambda>(s,_). P a s) (trace_call a) (\<lambda>_ (s,_). Q a s)"
  by (rule Hoare_toG[OF call_Gequiv Hp]) simp

lemma trace_call_local_out:
  "Hoare (\<lambda>(s,_). P a s) (trace_call a)
    (\<lambda>_ (s,tr). tr \<Turnstile>\<^sub>t (\<up>\<^sub>t (ts\<up> (Out a) (\<lambda>s'. s'=s))))"
proof -
  have normal: "Hoare_nrm ATrue (trace_call a)
    (\<lambda>_ (s,tr). tr \<Turnstile>\<^sub>t (\<up>\<^sub>t (ts\<up> (Out a) (\<lambda>s'. s'=s))))"
    unfolding trace_call_def OmegaFix_Operations.Rec_def
    apply (rule Hoare_nrm_BW_fix[where P="\<lambda>_. ATrue"])
    subgoal for W a
      unfolding trace_call_f_def
      apply (rule Hoare_nrm_skip)
      apply (rule Hoare_nrm_skip)
      unfolding Hoare_nrm_def track_def Gupdate_def track_f_def
      by (auto simp: app_last_atom tsAtom_def split: prod.splits)
    done
  show ?thesis using normal trace_call_Hp[of a]
    unfolding Hoare_nrm_def Hoare_def ATrue_def by (auto split: prod.splits)
qed

lemma trace_call_local_prop:
  "Hoare (\<lambda>(s,_). P a s) (trace_call a)
    (\<lambda>_ (s,tr). tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (Out a) (Q a))))"
proof -
  have combine: "Hoare (\<lambda>(s,_). P a s) (trace_call a)
    (\<lambda>_ (s,tr). Q a s \<and> (tr \<Turnstile>\<^sub>t (\<up>\<^sub>t (ts\<up> (Out a) (\<lambda>s'. s'=s)))))"
    using trace_call_Hp[of a] trace_call_local_out[of a]
    unfolding Hoare_def ATrue_def by blast
  have post: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (tsAtom (Out a) (Q a)))"
    if Q: "Q a s" and L: "tr \<Turnstile>\<^sub>t (\<up>\<^sub>t (tsAtom (Out a) (\<lambda>s'. s'=s)))" for s tr
  proof -
    have mono: "tsAtom (Out a) (\<lambda>s'. s'=s) x \<Longrightarrow> tsAtom (Out a) (Q a) x" for x
      using Q unfolding tsAtom_def by (auto split: prod.splits)
    have "tr \<Turnstile>\<^sub>t (\<up>\<^sub>t (tsAtom (Out a) (Q a)))"
      by (rule last_atom_implies[OF mono L])
    then show ?thesis by (rule last_have_atom)
  qed
  show ?thesis using combine post unfolding Hoare_def by blast
qed

end

end

locale TraceRecurErr_Assertion_Operations =
  fixes P Q :: "'a \<Rightarrow> 's \<Rightarrow> bool"
begin

definition trace_in_implies :: "'a \<Rightarrow> ('a Tag,'s) TraceBasicErr.TR \<Rightarrow> bool" where
  "trace_in_implies a tr \<longleftrightarrow>
    ((tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (In a) (P a)))) \<longrightarrow>
     (tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (Out a) (Q a)))))"

lemma trace_in_implies_track_neq:
  "b\<noteq>a \<Longrightarrow> trace_in_implies a tr \<Longrightarrow> trace_in_implies a (tr@[(In b,s)])"
  unfolding trace_in_implies_def
  by (simp add: app_have_atom singleton_have_atom tsAtom_def)

lemma trace_in_implies_track_notP:
  "\<not> P a s \<Longrightarrow> trace_in_implies a tr \<Longrightarrow> trace_in_implies a (tr@[(In a,s)])"
  unfolding trace_in_implies_def
  by (simp add: app_have_atom singleton_have_atom tsAtom_def)

lemma trace_in_implies_track_out:
  "trace_in_implies a tr \<Longrightarrow> trace_in_implies a (tr@[(Out b,s)])"
  unfolding trace_in_implies_def
  by (simp add: app_have_atom singleton_have_atom tsAtom_def)

end

context TraceCall
begin

context
  fixes P Q :: "'a \<Rightarrow> 's \<Rightarrow> bool"
  assumes Hp: "\<And>a. Hoare (P a) (origin_prog a) (\<lambda>_. Q a)"
begin

interpretation T: TraceRecurErr_Assertion_Operations P Q .

theorem Hoare_trace_in_implies:
  "Hoare (\<lambda>(_,tr). tr=[]) (trace_call u) (\<lambda>_ (_,tr). T.trace_in_implies v tr)"
proof -
  let ?I = "\<lambda>(_,tr). T.trace_in_implies v tr"
  have known: "Hoare (\<lambda>(s,tr). P a s) (((trace_call_f ^^ n) (\<lambda>_. ProgramPO.bot)) a)
      (\<lambda>_ (s,tr). tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (Out a) (Q a))))" for n a
    using trace_call_local_prop[OF Hp, of a]
    unfolding trace_call_def Hoare_def function_Rec_nrm function_Rec_err by blast
  have finite: "Hoare ?I (((trace_call_f ^^ n) (\<lambda>_. ProgramPO.bot)) a) (\<lambda>_. ?I)" for n a
  proof (induction n arbitrary: a)
    case 0 show ?case by (simp add: Hoare_def ProgramPO.bot_def)
  next
    case (Suc n)
    let ?W = "(trace_call_f ^^ n) (\<lambda>_. ProgramPO.bot)"
    have next_step: "Hoare (\<lambda>(s,tr). P a s) (trace_call_f ?W a)
      (\<lambda>_ (s,tr). tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (Out a) (Q a))))" for a
    proof -
      have K: "Hoare (\<lambda>(s,tr). P a s) (((trace_call_f ^^ Suc n) (\<lambda>_. ProgramPO.bot)) a)
        (\<lambda>_ (s,tr). tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (Out a) (Q a))))"
        by (rule known)
      show ?thesis using K by simp
    qed
    have preserved: "keepG (T.trace_in_implies v) (f ?W a)" for a
      using trace_inv_f Suc.IH unfolding keep_trace_inv_def keepG_def by blast
    have body_keep: "Hoare ?I (f ?W a) (\<lambda>_. ?I)" for a
      using preserved[of a] unfolding keepG_def .
    have exit_keep: "Hoare ?I (track (Out a)) (\<lambda>_. ?I)" for a
      by (rule Hoare_track_inv) (auto intro: T.trace_in_implies_track_out)
    have step: "Hoare ?I (trace_call_f ?W a) (\<lambda>_. ?I)"
    proof (cases "a=v")
      case True
      have pos: "Hoare (\<lambda>(s,tr). T.trace_in_implies v tr \<and> P v s) (trace_call_f ?W v) (\<lambda>_. ?I)"
        using next_step[of v] unfolding Hoare_def T.trace_in_implies_def by blast
      have neg: "Hoare (\<lambda>(s,tr). T.trace_in_implies v tr \<and> \<not> P v s) (trace_call_f ?W v) (\<lambda>_. ?I)"
      proof -
        have enter: "Hoare (\<lambda>(s,tr). T.trace_in_implies v tr \<and> \<not> P v s) (track (In v)) (\<lambda>_. ?I)"
          unfolding Hoare_def track_def Gupdate_def track_f_def
          by (auto split: prod.splits intro: T.trace_in_implies_track_notP)
        show ?thesis unfolding trace_call_f_def[where W="?W" and a=v]
          by (rule Hoare_bind[OF enter]; rule Hoare_bind[OF body_keep exit_keep])
      qed
      show ?thesis using pos neg True unfolding Hoare_def by blast
    next
      case False
      have enter: "Hoare ?I (track (In a)) (\<lambda>_. ?I)"
        by (rule Hoare_track_inv) (auto intro: T.trace_in_implies_track_neq[OF False])
      show ?thesis unfolding trace_call_f_def[where W="?W" and a=a]
        by (rule Hoare_bind[OF enter]; rule Hoare_bind[OF body_keep exit_keep])
    qed
    show ?case using step by (simp only: funpow.simps comp_apply)
  qed
  have invariant: "Hoare ?I (trace_call u) (\<lambda>_. ?I)"
    using finite unfolding trace_call_def Hoare_def function_Rec_nrm function_Rec_err by blast
  have "T.trace_in_implies v []" unfolding T.trace_in_implies_def by (simp add: not_nil_have)
  with invariant show ?thesis unfolding Hoare_def by auto
qed

end

end

lemma trace_in_inversion:
  "tr \<Turnstile>\<^sub>t have_both (\<up>\<^sub>t (t\<up> (In a))) (\<up>\<^sub>t (t\<up> (In b))) \<Longrightarrow> a=b"
  unfolding last_satisfy_def have_both_def lift_def tAtom_def
  by (auto split: if_splits prod.splits)

lemma trace_in_out_inversion:
  "\<not> (tr \<Turnstile>\<^sub>t have_both (\<up>\<^sub>t (t\<up> (In a))) (\<up>\<^sub>t (t\<up> (Out b))))"
  unfolding last_satisfy_def have_both_def lift_def tAtom_def
  by (auto split: if_splits prod.splits)

method unfold_call = (unfold TraceRecurErr_Operations.trace_call_def TraceRecurErr_Operations.trace_call_f_def)

unbundle no trace_syntax

end
