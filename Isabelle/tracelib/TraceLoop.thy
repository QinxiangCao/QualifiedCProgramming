theory TraceLoop
  imports Trace_Loop_Invariants
begin

unbundle trace_syntax

datatype (plugins del: "quickcheck") 'a Tag = Entry 'a | Exit 'a

definition forset_f' :: "('a \<Rightarrow> ('s,'a Tag,unit) programT) \<Rightarrow>
  (('a\<Rightarrow>bool) \<Rightarrow> ('s,'a Tag,unit) programT) \<Rightarrow>
  ('a\<Rightarrow>bool) \<Rightarrow> ('s,'a Tag,unit) programT" where
  "forset_f' body W universe = choice
    (StateRelMonad.bind (get (\<lambda>_ a. universe a)) (\<lambda>a.
      StateRelMonad.bind (track (Entry a)) (\<lambda>_.
      StateRelMonad.bind (body a) (\<lambda>_.
      StateRelMonad.bind (track (Exit a)) (\<lambda>_. W (\<lambda>x. universe x \<and> x\<noteq>a))))))
    (StateRelMonad.bind (test' (universe=(\<lambda>_.False))) (\<lambda>_. StateRelMonad.ret ()))"

definition forset' :: "('a\<Rightarrow>bool) \<Rightarrow> ('a\<Rightarrow>('s,'a Tag,unit) programT) \<Rightarrow> ('s,'a Tag,unit) programT" where
  "forset' universe body = function_Rec (forset_f' body) universe"

definition snapshot_loop :: "('s\<Rightarrow>bool) \<Rightarrow> ('s,unit) program \<Rightarrow> ('s,unit) programTS" where
  "snapshot_loop cond body = StateRelMonad.bind trackS (\<lambda>_.
    whileP (\<lambda>(s,_). cond s) (StateRelMonad.bind (liftG body) (\<lambda>_. trackS)))"

context fixes default :: 's
begin

definition snapshot_inv :: "('s\<Rightarrow>bool) \<Rightarrow> ('s\<Rightarrow>bool) \<Rightarrow> 's \<Rightarrow> 's list \<Rightarrow> bool" where
  "snapshot_inv cond P0 s tr \<longleftrightarrow> tr\<noteq>[] \<and>
    P0 (if tr=[] then default else hd tr) \<and> (if tr=[] then default else last tr)=s \<and>
    (\<forall>i<length tr. cond (if i<length tr then tr!i else default) \<or> i=length tr-1)"

definition TraceShape :: "('s\<Rightarrow>bool) \<Rightarrow> ('s\<Rightarrow>bool) \<Rightarrow> 's \<Rightarrow> 's list \<Rightarrow> bool" where
  "TraceShape cond P0 s tr \<longleftrightarrow>
    P0 (if tr=[] then default else hd tr) \<and> (if tr=[] then default else last tr)=s \<and> \<not> cond s \<and>
    (\<forall>i<length tr-1. cond (if i<length tr then tr!i else default))"

lemma snapshot_inv_append:
  "snapshot_inv cond P0 s tr \<Longrightarrow> cond s \<Longrightarrow> snapshot_inv cond P0 s' (tr@[s'])"
proof (unfold snapshot_inv_def, intro conjI)
  assume H: "tr\<noteq>[] \<and> P0 (if tr=[] then default else hd tr) \<and>
    (if tr=[] then default else last tr)=s \<and>
    (\<forall>i<length tr. cond (if i<length tr then tr!i else default) \<or> i=length tr-1)"
    and C: "cond s"
  show "tr@[s']\<noteq>[]" by simp
  show "P0 (if tr@[s']=[] then default else hd (tr@[s']))" using H by (cases tr) auto
  show "(if tr@[s']=[] then default else last (tr@[s']))=s'" by simp
  show "\<forall>i<length (tr@[s']). cond (if i<length (tr@[s']) then (tr@[s'])!i else default) \<or> i=length (tr@[s'])-1"
  proof (intro allI impI)
    fix i assume i: "i<length (tr@[s'])"
    show "cond (if i<length (tr@[s']) then (tr@[s'])!i else default) \<or> i=length (tr@[s'])-1"
    proof (cases "i<length tr")
      case True
      have "cond (tr!i) \<or> i=length tr-1" using H True by auto
      moreover have "cond (tr!(length tr-1))" using H C by (auto simp: last_conv_nth)
      ultimately show ?thesis using True i by (simp add: nth_append) blast
    next
      case False then show ?thesis using i by simp
    qed
  qed
qed

theorem snapshot_loop_trace_shape:
  "Hoare (\<lambda>(s,tr). P0 s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). P0 (if tr=[] then default else hd tr) \<and>
      (if tr=[] then default else last tr)=s \<and> \<not> cond s \<and>
      (\<forall>i. 0\<le>i \<longrightarrow> i<length tr-1 \<longrightarrow> cond (if i<length tr then tr!i else default)))"
proof -
  let ?I = "\<lambda>(s,tr). snapshot_inv cond P0 s tr"
  have initial: "Hoare (\<lambda>(s,tr). P0 s \<and> tr=[]) trackS (\<lambda>_. ?I)"
    unfolding Hoare_def trackS_def Gupdate_def trackS_f_def snapshot_inv_def
    by (auto simp: less_Suc_eq split: prod.splits)
  have step: "Hoare (\<lambda>(s,tr). cond s \<and> snapshot_inv cond P0 s tr)
      (StateRelMonad.bind (liftG body) (\<lambda>_. trackS)) (\<lambda>_. ?I)"
    unfolding Hoare_def StateRelMonad.bind_def liftG_def trackS_def Gupdate_def trackS_f_def
    by (auto split: prod.splits intro: snapshot_inv_append)
  have loop: "Hoare ?I (whileP (\<lambda>(s,_).cond s) (StateRelMonad.bind (liftG body) (\<lambda>_.trackS)))
      (\<lambda>_ (s,tr). snapshot_inv cond P0 s tr \<and> \<not>cond s)"
  proof -
    have raw: "Hoare ?I (whileP (\<lambda>(s,_).cond s) (StateRelMonad.bind (liftG body) (\<lambda>_.trackS)))
      (\<lambda>_ st. ?I st \<and> \<not> (\<lambda>(s,_).cond s) st)"
      by (rule Hoare_whileP) (use step in \<open>auto simp: Hoare_def split: prod.splits\<close>)
    have post_eq: "(\<lambda>(_::unit) st. ?I st \<and> \<not>(\<lambda>(s,_).cond s) st) =
      (\<lambda>_ (s,tr). snapshot_inv cond P0 s tr \<and> \<not>cond s)"
      by (rule ext; rule ext) (auto split: prod.splits)
    show ?thesis using raw unfolding post_eq .
  qed
  have combined: "Hoare (\<lambda>(s,tr). P0 s \<and> tr=[])
    (snapshot_loop cond body) (\<lambda>_ (s,tr). snapshot_inv cond P0 s tr \<and> \<not>cond s)"
    unfolding snapshot_loop_def by (rule Hoare_bind[OF initial loop])
  show ?thesis
  proof (rule Hoare_conseq_post[OF _ combined])
    fix u :: unit and st :: "'s \<times> 's list"
    obtain s tr where st: "st=(s,tr)" by (cases st) auto
    assume H: "(\<lambda>_ (s,tr). snapshot_inv cond P0 s tr \<and> \<not>cond s) u st"
    have I: "snapshot_inv cond P0 s tr" and N: "\<not>cond s" using H by (simp_all add: st)
    have prefix: "cond (if i<length tr then tr!i else default)" if i: "i<length tr-1" for i
    proof -
      have bound: "i<length tr" and neq: "i\<noteq>length tr-1" using i by arith+
      have "cond (if i<length tr then tr!i else default) \<or> i=length tr-1"
        using I bound unfolding snapshot_inv_def by blast
      with neq show ?thesis by blast
    qed
    show "(\<lambda>_ (s,tr). P0 (if tr=[] then default else hd tr) \<and>
      (if tr=[] then default else last tr)=s \<and> \<not>cond s \<and>
      (\<forall>i. 0\<le>i \<longrightarrow> i<length tr-1 \<longrightarrow> cond (if i<length tr then tr!i else default))) u st"
      using I N prefix unfolding st snapshot_inv_def by auto
  qed
qed

theorem snapshot_loop_trace_shape_simple:
  "Hoare (\<lambda>(s,tr). P0 s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). TraceShape cond P0 s tr)"
proof -
  have H: "Hoare (\<lambda>(s,tr). P0 s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). P0 (if tr=[] then default else hd tr) \<and>
      (if tr=[] then default else last tr)=s \<and> \<not>cond s \<and>
      (\<forall>i. 0\<le>i \<longrightarrow> i<length tr-1 \<longrightarrow> cond (if i<length tr then tr!i else default)))"
    by (rule snapshot_loop_trace_shape)
  show ?thesis using H unfolding Hoare_def TraceShape_def by auto
qed

end

definition TraceHave :: "('s\<Rightarrow>bool) \<Rightarrow> 's list \<Rightarrow> bool" where
  "TraceHave P tr \<longleftrightarrow> tr \<Turnstile>\<^sub>S haveS (S\<up> P)"

definition TraceImplies :: "('s list\<Rightarrow>nat\<Rightarrow>bool) \<Rightarrow> ('s list\<Rightarrow>nat\<Rightarrow>bool) \<Rightarrow> 's list \<Rightarrow> bool" where
  "TraceImplies P Q tr \<longleftrightarrow> tr \<Turnstile>\<^sub>S (P \<longrightarrow>\<^sub>S Q)"

lemma TraceHave_set: "TraceHave P tr \<longleftrightarrow> (\<exists>x\<in>set tr. P x)"
  unfolding TraceHave_def by (rule state_trace_have_set)

lemma snapshot_loop_invariant:
  assumes initial: "\<And>s. P s \<Longrightarrow> R s [s]"
    and advance: "\<And>s tr s'. cond s \<Longrightarrow> R s tr \<Longrightarrow> body s () s' \<Longrightarrow> R s' (tr@[s'])"
  shows "Hoare (\<lambda>(s,tr). P s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). R s tr \<and> \<not>cond s)"
  using snapshot_iteration_invariant[OF initial advance]
  unfolding snapshot_loop_def by (simp only: case_prod_unfold)

context fixes default :: 's
begin

lemma trace_shape_have_exit:
  assumes excl: "\<And>s. Q s \<Longrightarrow> \<not>cond s"
    and shape: "TraceShape default cond (\<lambda>_.True) s tr"
    and hit: "TraceHave Q tr"
  shows "Q s"
proof -
  obtain i where i: "i<length tr" "Q (if i<length tr then tr!i else default)"
    using haveS_exists_nth[where tr=tr and P=Q and d=default] hit unfolding TraceHave_def by blast
  have nonempty: "tr\<noteq>[]" using i by auto
  have prefix: "i<length tr-1 \<Longrightarrow> cond (tr!i)" using shape i unfolding TraceShape_def by auto
  have nc: "\<not>cond (tr!i)" using excl[OF i(2)] i(1) by simp
  have not_prefix: "\<not>i<length tr-1" using nc prefix by blast
  have "i=length tr-1" using not_prefix i by arith
  with shape i nonempty show ?thesis unfolding TraceShape_def by (simp add: last_conv_nth)
qed

lemma trace_shape_have_exit_trace:
  assumes "\<And>s. Q s \<Longrightarrow> \<not>cond s" "TraceShape default cond (\<lambda>_.True) s tr"
  shows "TraceImplies (haveS (S\<up> Q)) (S\<up> Q) tr"
proof -
  have "Q s" if H: "TraceHave Q tr" by (rule trace_shape_have_exit[OF assms H])
  moreover have "TraceHave Q tr \<Longrightarrow> tr\<noteq>[]" unfolding TraceHave_def using not_nil_haveS by blast
  ultimately show ?thesis using assms(2)
    unfolding TraceImplies_def impliesS_def trace_implies_def last_satisfyS_def TraceHave_def TraceShape_def sLift_def
    by (auto simp: last_conv_nth)
qed

theorem snapshot_loop_have_exit:
  fixes cond Q :: "'s \<Rightarrow> bool" and body :: "('s,unit) program"
  assumes excl: "\<And>s. Q s \<Longrightarrow> \<not>cond s"
  shows "
    Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
      (\<lambda>_ (_,tr). TraceImplies (haveS (S\<up> Q)) (S\<up> Q) tr)"
proof -
  have shape: "Hoare (\<lambda>(s,tr). True \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). TraceShape default cond (\<lambda>_.True) s tr)"
    by (rule snapshot_loop_trace_shape_simple)
  have close: "TraceImplies (haveS (S\<up> Q)) (S\<up> Q) tr"
    if H: "TraceShape default cond (\<lambda>_.True) s tr" for s tr
    by (rule trace_shape_have_exit_trace[OF excl H])
  show ?thesis using shape close
    unfolding Hoare_def case_prod_unfold by blast
qed

theorem snapshot_loop_have_final:
  fixes cond Q :: "'s \<Rightarrow> bool" and body :: "('s,unit) program"
  assumes excl: "\<And>s. Q s \<Longrightarrow> \<not>cond s"
  shows "
    Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body) (\<lambda>_ (s,tr). TraceHave Q tr \<longrightarrow> Q s)"
proof -
  have shape: "Hoare (\<lambda>(s,tr). True \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). TraceShape default cond (\<lambda>_.True) s tr)"
    by (rule snapshot_loop_trace_shape_simple)
  have close: "Q s" if H: "TraceShape default cond (\<lambda>_.True) s tr" "TraceHave Q tr" for s tr
    by (rule trace_shape_have_exit[OF excl H])
  show ?thesis using shape close
    unfolding Hoare_def case_prod_unfold by blast
qed

end

theorem snapshot_loop_initial_have:
  assumes imp: "\<And>s. P s \<Longrightarrow> Q s"
  shows "Hoare (\<lambda>(s,tr). P s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). TraceHave Q tr)"
proof -
  have invariant: "Hoare (\<lambda>(s,tr). P s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). TraceHave Q tr \<and> \<not>cond s)"
    by (rule snapshot_loop_invariant) (auto simp: TraceHave_set intro: imp)
  show ?thesis using invariant unfolding Hoare_def by auto
qed

theorem snapshot_loop_inner_have:
  assumes cond: "\<And>s. inner_cond s \<Longrightarrow> cond s"
    and body: "Hoare (\<lambda>s. inner_inv s \<and> inner_cond s) body (\<lambda>_. inner_inv)"
  shows "Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). let I=inner_inv; INC=(\<lambda>s. inner_inv s \<and> \<not>inner_cond s) in
      TraceImplies (haveS (S\<up> I)) (haveS (S\<up> INC)) tr)"
proof -
  let ?INC = "\<lambda>s. inner_inv s \<and> \<not>inner_cond s"
  let ?R = "\<lambda>s tr. TraceHave ?INC tr \<or> \<not>TraceHave inner_inv tr \<or> (inner_inv s \<and> inner_cond s)"
  have init: "?R s [s]" for s by (auto simp: TraceHave_set)
  have advance: "?R s' (tr@[s'])" if "cond s" "?R s tr" "body s () s'" for s tr s'
  proof -
    have step: "inner_inv s \<and> inner_cond s \<Longrightarrow> inner_inv s'"
      using body that(3) unfolding Hoare_def by blast
    show ?thesis using that(2) step by (auto simp: TraceHave_set; blast)
  qed
  have invariant: "Hoare (\<lambda>(s,tr). True \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). ?R s tr \<and> \<not>cond s)"
    by (rule snapshot_loop_invariant) (use init advance in auto)
  show ?thesis using invariant cond
    unfolding Hoare_def TraceImplies_def impliesS_def trace_implies_def last_satisfyS_def TraceHave_def Let_def
    by (auto split: prod.splits; blast)
qed

lemma last_app_single:
  "(if l@[x]=[] then d else last (l@[x]))=x"
  by simp

theorem snapshot_loop_step_have:
  assumes body: "Hoare (\<lambda>s. P s \<and> cond s) body (\<lambda>_. Q)"
  shows "Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). let PC=(\<lambda>s. P s \<and> cond s) in
      TraceImplies (haveS (S\<up> PC)) (haveS (S\<up> Q)) tr)"
proof -
  let ?PC = "\<lambda>s. P s \<and> cond s"
  let ?R = "\<lambda>s tr. TraceHave Q tr \<or> \<not>TraceHave ?PC tr \<or> ?PC s"
  have init: "?R s [s]" for s by (auto simp: TraceHave_set)
  have advance: "?R s' (tr@[s'])" if "cond s" "?R s tr" "body s () s'" for s tr s'
  proof -
    have step: "?PC s \<Longrightarrow> Q s'" using body that(3) unfolding Hoare_def by blast
    show ?thesis using that(2) step by (auto simp: TraceHave_set; blast)
  qed
  have invariant: "Hoare (\<lambda>(s,tr). True \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). ?R s tr \<and> \<not>cond s)"
    by (rule snapshot_loop_invariant) (use init advance in auto)
  show ?thesis using invariant
    unfolding Hoare_def TraceImplies_def impliesS_def trace_implies_def last_satisfyS_def TraceHave_def Let_def
    by (auto split: prod.splits)
qed

unbundle no trace_syntax

end
