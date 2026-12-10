theory TraceLoopErr
  imports Error_Trace_Projection Trace_Adjacency
begin

unbundle trace_syntax

datatype (plugins del: "quickcheck") 'a Tag = Entry 'a | Exit 'a

definition forset_f' :: "('a \<Rightarrow> ('s,'a Tag,unit) TraceBasicErr.programT) \<Rightarrow>
  (('a\<Rightarrow>bool) \<Rightarrow> ('s,'a Tag,unit) TraceBasicErr.programT) \<Rightarrow>
  ('a\<Rightarrow>bool) \<Rightarrow> ('s,'a Tag,unit) TraceBasicErr.programT" where
  "forset_f' body W universe = MonadErrBasic.choice
    (MonadErr.bind (MonadErrBasic.get (\<lambda>_ a. universe a)) (\<lambda>a.
      MonadErr.bind (TraceBasicErr.track (Entry a)) (\<lambda>_.
      MonadErr.bind (body a) (\<lambda>_.
      MonadErr.bind (TraceBasicErr.track (Exit a)) (\<lambda>_. W (\<lambda>x. universe x \<and> x\<noteq>a))))))
    (MonadErr.bind (MonadErrBasic.testPure (universe=(\<lambda>_.False))) (\<lambda>_. MonadErr.ret ()))"

definition forset' :: "('a\<Rightarrow>bool) \<Rightarrow> ('a\<Rightarrow>('s,'a Tag,unit) TraceBasicErr.programT) \<Rightarrow> ('s,'a Tag,unit) TraceBasicErr.programT" where
  "forset' universe body = MonadErrLoop.function_Rec (forset_f' body) universe"

definition snapshot_loop :: "('s\<Rightarrow>bool) \<Rightarrow> ('s,unit) MonadErrBasic.program \<Rightarrow> ('s,unit) TraceBasicErr.programTS" where
  "snapshot_loop cond body = MonadErr.bind TraceBasicErr.trackS (\<lambda>_.
    MonadErrLoop.whileP (\<lambda>(s,_). cond s) (MonadErr.bind (GhostCodeErr.liftG body) (\<lambda>_. TraceBasicErr.trackS)))"

lemma Gequiv_snapshot_loop:
  "GhostCodeErr.Gequiv (MonadErrLoop.whileP cond body) (snapshot_loop cond body)"
  unfolding snapshot_loop_def TraceBasicErr.trackS_def
  apply (rule GhostCodeErr.Gequiv_Gupdate_l)
   apply (rule TraceBasicErr.trackS_live)
  apply (rule GhostCodeErr.Gequiv_whileP)
  apply (rule GhostCodeErr.Gequiv_Gupdate_r)
   apply (rule TraceBasicErr.trackS_live)
  apply (rule GhostCodeErr.Gequiv_liftG)
  done

context fixes default :: 's
begin

definition snapshot_inv :: "('s\<Rightarrow>bool) \<Rightarrow> ('s\<Rightarrow>bool) \<Rightarrow> 's \<Rightarrow> 's list \<Rightarrow> bool" where
  "snapshot_inv cond P0 s tr \<longleftrightarrow> tr\<noteq>[] \<and>
    P0 (if tr=[] then default else hd tr) \<and> (if tr=[] then default else last tr)=s \<and>
    (\<forall>i<length tr. cond (if i<length tr then tr!i else default) \<or> i=length tr-1)"

end

locale SnapshotBodySafe =
  fixes body :: "('s,unit) MonadErrBasic.program"
  assumes snapshot_body_safe: "MonadErrHoare.Hoare MonadErrBasic.ATrue body (\<lambda>_ _.True)"

method prove_snapshot_body_safe =
  (unfold_locales, (assumption | MonadErrHoare.hoare_auto))

method_setup prove_snapshot_body_safe_by = \<open>
  Attrib.thm >> (fn fact => fn ctxt => Method.SIMPLE_METHOD'
    (fn i => resolve_tac ctxt [@{thm SnapshotBodySafe.intro}] i THEN resolve_tac ctxt [fact] i))
\<close> "Use the supplied complete body-safety proof"

context fixes default :: 's
begin

definition TraceShape :: "('s\<Rightarrow>bool) \<Rightarrow> ('s\<Rightarrow>bool) \<Rightarrow> 's \<Rightarrow> 's list \<Rightarrow> bool" where
  "TraceShape cond P0 s tr \<longleftrightarrow>
    P0 (if tr=[] then default else hd tr) \<and> (if tr=[] then default else last tr)=s \<and> \<not>cond s \<and>
    (\<forall>i<length tr-1. cond (if i<length tr then tr!i else default))"

end

definition TraceHave :: "('s\<Rightarrow>bool) \<Rightarrow> 's list \<Rightarrow> bool" where
  "TraceHave P tr \<longleftrightarrow> tr \<Turnstile>\<^sub>S haveS (S\<up> P)"

definition TraceImplies :: "('s list\<Rightarrow>nat\<Rightarrow>bool) \<Rightarrow> ('s list\<Rightarrow>nat\<Rightarrow>bool) \<Rightarrow> 's list \<Rightarrow> bool" where
  "TraceImplies P Q tr \<longleftrightarrow> tr \<Turnstile>\<^sub>S (P \<longrightarrow>\<^sub>S Q)"

definition AbsRel :: "(nat\<Rightarrow>'l\<Rightarrow>'s\<Rightarrow>bool) \<Rightarrow> (nat\<Rightarrow>'l\<Rightarrow>'s\<Rightarrow>bool) \<Rightarrow>
  nat \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> bool" where
  "AbsRel P Q n s1 s2 \<longleftrightarrow> (\<forall>l. P n l s1 \<longrightarrow> Q n l s2)"

context fixes default :: 's
begin

definition TraceAbsRel :: "(nat\<Rightarrow>'l\<Rightarrow>'s\<Rightarrow>bool) \<Rightarrow> (nat\<Rightarrow>'l\<Rightarrow>'s\<Rightarrow>bool) \<Rightarrow> 's list \<Rightarrow> bool" where
  "TraceAbsRel P Q tr \<longleftrightarrow> (\<forall>i j. i<j \<longrightarrow> j<length tr \<longrightarrow>
    AbsRel P Q (j-i) (if i<length tr then tr!i else default) (if j<length tr then tr!j else default))"

end

lemma snapshot_normal_equation:
  "MonadErrHoarePartial.Hoare_nrm P (snapshot_loop cond body) Q \<longleftrightarrow>
    StateRelHoare.Hoare P (TraceLoop.snapshot_loop cond (MonadErr.nrm body)) Q"
  by (simp only: normal_Hoare_projection snapshot_loop_def normal_snapshot_projection)

lemma normal_shape_rule:
  fixes default :: 's and body :: "('s,unit) MonadErrBasic.program"
  shows "MonadErrHoarePartial.Hoare_nrm (\<lambda>(s,tr). P0 s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). TraceShape default cond P0 s tr)"
  unfolding snapshot_normal_equation TraceShape_def
  by (rule TraceLoop.snapshot_loop_trace_shape_simple[unfolded TraceLoop.TraceShape_def])

lemma normal_exit_rule:
  "(\<And>s. Q s \<Longrightarrow> \<not>cond s) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
      (\<lambda>_ (_,tr). TraceImplies (haveS (S\<up> Q)) (S\<up> Q) tr)"
  unfolding snapshot_normal_equation TraceImplies_def
  by (rule TraceLoop.snapshot_loop_have_exit[unfolded TraceLoop.TraceImplies_def])

lemma normal_final_rule:
  "(\<And>s. Q s \<Longrightarrow> \<not>cond s) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
      (\<lambda>_ (s,tr). TraceHave Q tr \<longrightarrow> Q s)"
  unfolding snapshot_normal_equation TraceHave_def
  by (rule TraceLoop.snapshot_loop_have_final[unfolded TraceLoop.TraceHave_def])

lemma normal_initial_rule:
  "(\<And>s. P s \<Longrightarrow> Q s) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>(s,tr). P s \<and> tr=[]) (snapshot_loop cond body)
      (\<lambda>_ (_,tr). TraceHave Q tr)"
  unfolding snapshot_normal_equation TraceHave_def
  by (rule TraceLoop.snapshot_loop_initial_have[unfolded TraceLoop.TraceHave_def])

lemma normal_inner_rule:
  assumes cond: "\<And>s. inner_cond s \<Longrightarrow> cond s"
    and body: "MonadErrHoarePartial.Hoare_nrm (\<lambda>s. inner_inv s \<and> inner_cond s) body (\<lambda>_.inner_inv)"
  shows "MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). let I=inner_inv; INC=(\<lambda>s. inner_inv s \<and> \<not>inner_cond s) in
      TraceImplies (haveS (S\<up> I)) (haveS (S\<up> INC)) tr)"
proof -
  have Hbody: "StateRelHoare.Hoare (\<lambda>s. inner_inv s \<and> inner_cond s) (MonadErr.nrm body) (\<lambda>_.inner_inv)"
    using body unfolding normal_Hoare_projection .
  show ?thesis unfolding snapshot_normal_equation TraceImplies_def
    by (rule TraceLoop.snapshot_loop_inner_have[unfolded TraceLoop.TraceImplies_def, OF cond Hbody])
qed

lemma normal_step_rule:
  assumes body: "MonadErrHoarePartial.Hoare_nrm (\<lambda>s. P s \<and> cond s) body (\<lambda>_.Q)"
  shows "MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). let PC=(\<lambda>s. P s \<and> cond s) in
      TraceImplies (haveS (S\<up> PC)) (haveS (S\<up> Q)) tr)"
proof -
  have Hbody: "StateRelHoare.Hoare (\<lambda>s. P s \<and> cond s) (MonadErr.nrm body) (\<lambda>_.Q)"
    using body unfolding normal_Hoare_projection .
  show ?thesis unfolding snapshot_normal_equation TraceImplies_def
    by (rule TraceLoop.snapshot_loop_step_have[unfolded TraceLoop.TraceImplies_def, OF Hbody])
qed

lemma normal_adjacent_rule:
  fixes default :: 's and body :: "('s,unit) MonadErrBasic.program"
  assumes step: "\<And>l. MonadErrHoarePartial.Hoare_nrm (P 1 l) body (\<lambda>_.Q 1 l)"
  shows "MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). \<forall>i<length tr-1. AbsRel P Q 1
      (if i<length tr then tr!i else default) (if Suc i<length tr then tr!Suc i else default))"
proof -
  let ?A = "\<lambda>tr. \<forall>i<length tr-1. AbsRel P Q 1 (tr!i) (tr!Suc i)"
  let ?R = "\<lambda>s tr. tr\<noteq>[] \<and> last tr=s \<and> ?A tr"
  have initial: "?R s [s]" for s by simp
  have advance: "?R s' (tr@[s'])" if "cond s" "?R s tr" "MonadErr.nrm body s () s'" for s tr s'
  proof -
    have edge: "AbsRel P Q 1 s s'" using step that(3)
      unfolding MonadErrHoarePartial.Hoare_nrm_def AbsRel_def by blast
    have adjacent: "?A (tr@[s'])"
      by (intro allI impI;
          rule adjacent_append[where R="AbsRel P Q 1" and xs=tr and s=s and s'=s'])
        (use that(2) edge in auto)
    show ?thesis using adjacent by simp
  qed
  have raw: "StateRelHoare.Hoare (\<lambda>(s,tr). True \<and> tr=[])
    (TraceLoop.snapshot_loop cond (MonadErr.nrm body)) (\<lambda>_ (s,tr). ?R s tr \<and> \<not>cond s)"
    by (rule TraceLoop.snapshot_loop_invariant) (use initial advance in auto)
  have normal: "MonadErrHoarePartial.Hoare_nrm (\<lambda>(s,tr). True \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). ?R s tr \<and> \<not>cond s)"
    unfolding snapshot_normal_equation by (rule raw)
  have post: "\<forall>i<length tr-1. AbsRel P Q 1
      (if i<length tr then tr!i else default) (if Suc i<length tr then tr!Suc i else default)"
    if "?R s tr" for s tr
  proof (intro allI impI)
    fix i assume i: "i<length tr-1"
    have bounds: "i<length tr" "Suc i<length tr" using i by arith+
    have edge: "AbsRel P Q 1 (tr!i) (tr!Suc i)" using that i by blast
    show "AbsRel P Q 1 (if i<length tr then tr!i else default)
      (if Suc i<length tr then tr!Suc i else default)" using edge bounds by simp
  qed
  show ?thesis using normal post unfolding MonadErrHoarePartial.Hoare_nrm_def case_prod_unfold by blast
qed

lemma adjacent_trace_closed:
  fixes default :: 's and tr :: "'s list"
  assumes compose: "\<And>s1 s2 s3 m n. AbsRel P Q m s1 s2 \<Longrightarrow> AbsRel P Q n s2 s3 \<Longrightarrow> AbsRel P Q (m+n) s1 s3"
    and adjacent: "\<And>i. i<length tr-1 \<Longrightarrow> AbsRel P Q 1 (tr!i) (tr!Suc i)"
  shows "TraceAbsRel default P Q tr"
proof (unfold TraceAbsRel_def, intro allI impI)
  fix i j assume ij: "i<j" and j: "j<length tr"
  have i: "i<length tr" using ij j by arith
  have result: "AbsRel P Q (j-i) (tr!i) (tr!j)"
    by (rule adjacent_composes[where R="AbsRel P Q" and xs=tr, OF compose adjacent ij j])
  show "AbsRel P Q (j-i) (if i<length tr then tr!i else default) (if j<length tr then tr!j else default)"
    using result i j by simp
qed

lemma normal_absrel_trace_rule:
  fixes default :: 's and body :: "('s,unit) MonadErrBasic.program"
  assumes step: "\<And>l. MonadErrHoarePartial.Hoare_nrm (P 1 l) body (\<lambda>_.Q 1 l)"
    and compose: "\<And>s1 s2 s3 m n. AbsRel P Q m s1 s2 \<Longrightarrow> AbsRel P Q n s2 s3 \<Longrightarrow> AbsRel P Q (m+n) s1 s3"
  shows "MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). TraceAbsRel default P Q tr)"
proof -
  have post: "TraceAbsRel default P Q tr"
    if A: "\<forall>i<length tr-1. AbsRel P Q 1 (if i<length tr then tr!i else default)
      (if Suc i<length tr then tr!Suc i else default)" for tr
  proof (rule adjacent_trace_closed[OF compose])
    fix i assume i: "i<length tr-1"
    have bounds: "i<length tr" "Suc i<length tr" using i by arith+
    have edge: "AbsRel P Q 1 (if i<length tr then tr!i else default)
      (if Suc i<length tr then tr!Suc i else default)" using A i by blast
    show "AbsRel P Q 1 (tr!i) (tr!Suc i)" using edge bounds by simp
  qed
  have H: "MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). \<forall>i<length tr-1. AbsRel P Q 1 (if i<length tr then tr!i else default)
      (if Suc i<length tr then tr!Suc i else default))"
    by (rule normal_adjacent_rule; rule step)
  show ?thesis using H post unfolding MonadErrHoarePartial.Hoare_nrm_def case_prod_unfold by blast
qed

context SnapshotBodySafe
begin

lemma snapshot_loop_safe:
  "MonadErrHoare.Hoare MonadErrBasic.ATrue (snapshot_loop cond body) (\<lambda>_ _.True)"
proof -
  have step: "MonadErrHoare.Hoare (\<lambda>s. cond s \<and> MonadErrBasic.ATrue s) body (\<lambda>_.MonadErrBasic.ATrue)"
    using snapshot_body_safe unfolding MonadErrHoare.Hoare_def MonadErrBasic.ATrue_def by blast
  have raw: "MonadErrHoare.Hoare MonadErrBasic.ATrue (MonadErrLoop.whileP cond body)
    (\<lambda>_ s. MonadErrBasic.ATrue s \<and> \<not>cond s)"
    by (rule MonadErrHoare.Hoare_whileP[OF step])
  have safe: "MonadErrHoare.Hoare MonadErrBasic.ATrue (MonadErrLoop.whileP cond body) (\<lambda>_ _.True)"
    using raw unfolding MonadErrHoare.Hoare_def by blast
  have pair: "MonadErrHoare.Hoare MonadErrBasic.ATrue (snapshot_loop cond body) (\<lambda>_ (s,tr). True)"
    by (rule GhostCodeErr.Hoare_toG[OF Gequiv_snapshot_loop safe]) (simp add: MonadErrBasic.ATrue_def)
  show ?thesis using pair by (simp only: case_prod_unfold)
qed

theorem snapshot_loop_trace_shape:
  fixes default :: 's
  shows "MonadErrHoare.Hoare (\<lambda>(s,tr). P0 s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). TraceShape default cond P0 s tr)"
  by (rule full_Hoare_from_normal_safe[OF normal_shape_rule snapshot_loop_safe])

end

lemma trace_shape_have_exit:
  fixes default :: 's
  shows "(\<And>s. Q s \<Longrightarrow> \<not>cond s) \<Longrightarrow>
    TraceShape default cond (\<lambda>_.True) s tr \<Longrightarrow> TraceHave Q tr \<Longrightarrow> Q s"
  unfolding TraceShape_def TraceHave_def
  by (rule TraceLoop.trace_shape_have_exit[unfolded TraceLoop.TraceShape_def TraceLoop.TraceHave_def])

lemma trace_shape_have_exit_trace:
  fixes default :: 's
  shows "(\<And>s. Q s \<Longrightarrow> \<not>cond s) \<Longrightarrow>
    TraceShape default cond (\<lambda>_.True) s tr \<Longrightarrow>
    TraceImplies (haveS (S\<up> Q)) (S\<up> Q) tr"
  unfolding TraceShape_def TraceImplies_def
  by (rule TraceLoop.trace_shape_have_exit_trace[unfolded TraceLoop.TraceShape_def TraceLoop.TraceImplies_def])

context SnapshotBodySafe
begin

theorem snapshot_loop_have_exit:
  assumes excl: "\<And>s. Q s \<Longrightarrow> \<not>cond s"
  shows "MonadErrHoare.Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). TraceImplies (haveS (S\<up> Q)) (S\<up> Q) tr)"
  by (rule full_Hoare_from_normal_safe[OF normal_exit_rule[OF excl] snapshot_loop_safe])

theorem snapshot_loop_have_final:
  assumes excl: "\<And>s. Q s \<Longrightarrow> \<not>cond s"
  shows "MonadErrHoare.Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). TraceHave Q tr \<longrightarrow> Q s)"
  by (rule full_Hoare_from_normal_safe[OF normal_final_rule[OF excl] snapshot_loop_safe])

theorem snapshot_loop_initial_have:
  assumes imp: "\<And>s. P s \<Longrightarrow> Q s"
  shows "MonadErrHoare.Hoare (\<lambda>(s,tr). P s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). TraceHave Q tr)"
  by (rule full_Hoare_from_normal_safe[OF normal_initial_rule[OF imp] snapshot_loop_safe])

theorem snapshot_loop_inner_have:
  assumes cond: "\<And>s. inner_cond s \<Longrightarrow> cond s"
    and step: "MonadErrHoare.Hoare (\<lambda>s. inner_inv s \<and> inner_cond s) body (\<lambda>_.inner_inv)"
  shows "MonadErrHoare.Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). let I=inner_inv; INC=(\<lambda>s. inner_inv s \<and> \<not>inner_cond s) in
      TraceImplies (haveS (S\<up> I)) (haveS (S\<up> INC)) tr)"
  by (rule full_Hoare_from_normal_safe[OF normal_inner_rule[OF cond
      MonadErrHoarePartial.Hoare_implies_nrm[OF step]] snapshot_loop_safe])

lemma snapshot_loop_AbsRel:
  fixes default :: 's
  assumes step: "\<And>l. MonadErrHoare.Hoare (P 1 l) body (\<lambda>_.Q 1 l)"
  shows "MonadErrHoare.Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). \<forall>i<length tr-1. AbsRel P Q 1
      (if i<length tr then tr!i else default) (if Suc i<length tr then tr!Suc i else default))"
proof (rule full_Hoare_from_normal_safe[OF _ snapshot_loop_safe])
  show "MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). \<forall>i<length tr-1. AbsRel P Q 1
      (if i<length tr then tr!i else default) (if Suc i<length tr then tr!Suc i else default))"
    by (rule normal_adjacent_rule; rule MonadErrHoarePartial.Hoare_implies_nrm; rule step)
qed

theorem snapshot_loop_AbsRel_trace:
  fixes default :: 's
  assumes step: "\<And>l. MonadErrHoare.Hoare (P 1 l) body (\<lambda>_.Q 1 l)"
    and compose: "\<And>s1 s2 s3 m n. AbsRel P Q m s1 s2 \<Longrightarrow> AbsRel P Q n s2 s3 \<Longrightarrow> AbsRel P Q (m+n) s1 s3"
  shows "MonadErrHoare.Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). TraceAbsRel default P Q tr)"
proof (rule full_Hoare_from_normal_safe[OF _ snapshot_loop_safe])
  show "MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). TraceAbsRel default P Q tr)"
    apply (rule normal_absrel_trace_rule)
     apply (rule MonadErrHoarePartial.Hoare_implies_nrm)
     apply (rule step)
    using compose by blast
qed

end

lemma last_app_single: "(if xs@[x]=[] then d else last (xs@[x]))=x"
  by simp

lemma nth_last_nonempty:
  "xs\<noteq>[] \<Longrightarrow> (if length xs-1<length xs then xs!(length xs-1) else dn) =
    (if xs=[] then dl else last xs)"
  by (simp add: last_conv_nth)

lemma nth_app_single_last:
  "(if length xs<length (xs@[x]) then (xs@[x])!length xs else d)=x"
  by (simp add: nth_append)

lemma trace_absrel_extend:
  fixes default :: 's
  assumes compose: "\<And>s1 s2 s3 m n. AbsRel P Q m s1 s2 \<Longrightarrow> AbsRel P Q n s2 s3 \<Longrightarrow> AbsRel P Q (m+n) s1 s3"
    and ne: "tr\<noteq>[]" and last: "(if tr=[] then default else last tr)=sold"
    and old: "TraceAbsRel default P Q tr" and edge: "AbsRel P Q 1 sold s'"
  shows "TraceAbsRel default P Q (tr@[s'])"
proof -
  have last_raw: "last tr=sold" using last ne by simp
  have adjacent: "AbsRel P Q 1 (tr!i) (tr!Suc i)" if i: "i<length tr-1" for i
  proof -
    have bound: "i<length tr" "Suc i<length tr" using i by arith+
    have "AbsRel P Q (Suc i-i) (if i<length tr then tr!i else default)
      (if Suc i<length tr then tr!Suc i else default)"
      using old bound unfolding TraceAbsRel_def by blast
    then show ?thesis using bound by simp
  qed
  show ?thesis
  proof (rule adjacent_trace_closed[OF compose])
    fix i assume bound: "i<length (tr@[s'])-1"
    show "AbsRel P Q 1 ((tr@[s'])!i) ((tr@[s'])!Suc i)"
      by (rule adjacent_append[where R="AbsRel P Q 1", OF ne last_raw adjacent edge bound])
  qed
qed

context SnapshotBodySafe
begin

theorem snapshot_loop_step_have:
  assumes step: "MonadErrHoare.Hoare (\<lambda>s. P s \<and> cond s) body (\<lambda>_.Q)"
  shows "MonadErrHoare.Hoare (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). let PC=(\<lambda>s. P s \<and> cond s) in
      TraceImplies (haveS (S\<up> PC)) (haveS (S\<up> Q)) tr)"
  by (rule full_Hoare_from_normal_safe[OF normal_step_rule[OF
      MonadErrHoarePartial.Hoare_implies_nrm[OF step]] snapshot_loop_safe])

end

theorem snapshot_loop_trace_shape_nrm:
  fixes default :: 's and body :: "('s,unit) MonadErrBasic.program"
  shows "MonadErrHoarePartial.Hoare_nrm (\<lambda>(s,tr). P0 s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). TraceShape default cond P0 s tr)"
  by (rule normal_shape_rule)

theorem snapshot_loop_have_exit_nrm:
  "(\<And>s. Q s \<Longrightarrow> \<not>cond s) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). TraceImplies (haveS (S\<up> Q)) (S\<up> Q) tr)"
  by (rule normal_exit_rule)

theorem snapshot_loop_have_final_nrm:
  "(\<And>s. Q s \<Longrightarrow> \<not>cond s) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (s,tr). TraceHave Q tr \<longrightarrow> Q s)"
  by (rule normal_final_rule)

theorem snapshot_loop_initial_have_nrm:
  "(\<And>s. P s \<Longrightarrow> Q s) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>(s,tr). P s \<and> tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). TraceHave Q tr)"
  by (rule normal_initial_rule)

theorem snapshot_loop_inner_have_nrm:
  "(\<And>s. inner_cond s \<Longrightarrow> cond s) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>s. inner_inv s \<and> inner_cond s) body (\<lambda>_.inner_inv) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). let I=inner_inv; INC=(\<lambda>s. inner_inv s \<and> \<not>inner_cond s) in
      TraceImplies (haveS (S\<up> I)) (haveS (S\<up> INC)) tr)"
  by (rule normal_inner_rule)

theorem snapshot_loop_step_have_nrm:
  "MonadErrHoarePartial.Hoare_nrm (\<lambda>s. P s \<and> cond s) body (\<lambda>_.Q) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
    (\<lambda>_ (_,tr). let PC=(\<lambda>s. P s \<and> cond s) in
      TraceImplies (haveS (S\<up> PC)) (haveS (S\<up> Q)) tr)"
  by (rule normal_step_rule)

theorem snapshot_loop_AbsRel_trace_nrm:
  fixes default :: 's and body :: "('s,unit) MonadErrBasic.program"
  shows "(\<And>l. MonadErrHoarePartial.Hoare_nrm (P 1 l) body (\<lambda>_.Q 1 l)) \<Longrightarrow>
    (\<And>s1 s2 s3 m n. AbsRel P Q m s1 s2 \<Longrightarrow> AbsRel P Q n s2 s3 \<Longrightarrow> AbsRel P Q (m+n) s1 s3) \<Longrightarrow>
    MonadErrHoarePartial.Hoare_nrm (\<lambda>(_,tr). tr=[]) (snapshot_loop cond body)
      (\<lambda>_ (_,tr). TraceAbsRel default P Q tr)"
  by (rule normal_absrel_trace_rule)

unbundle no trace_syntax

end
