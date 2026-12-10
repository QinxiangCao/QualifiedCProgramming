theory TraceStatement
  imports TraceBasic TraceLogic
begin

unbundle trace_syntax

record ('stmt,'tag) statement_trace_data =
  statement_before :: "'stmt \<Rightarrow> 'tag"
  statement_after :: "'stmt \<Rightarrow> 'tag"

locale StatementTrace_Operations =
  fixes D :: "('stmt,'tag) statement_trace_data"

locale StatementTrace = StatementTrace_Operations D
  for D :: "('stmt,'tag) statement_trace_data" +
  assumes statement_before_injective: "\<And>x y. statement_before D x = statement_before D y \<Longrightarrow> x=y"
    and statement_after_injective: "\<And>x y. statement_after D x = statement_after D y \<Longrightarrow> x=y"
    and statement_before_after_disjoint: "\<And>x y. statement_before D x \<noteq> statement_after D y"

context StatementTrace_Operations
begin

definition trace_statement :: "'stmt \<Rightarrow> ('s,'tag,'a) programT \<Rightarrow> ('s,'tag,'a) programT" where
  "trace_statement stmt body = StateRelMonad.bind (track (statement_before D stmt))
    (\<lambda>_. StateRelMonad.bind body (\<lambda>x.
      StateRelMonad.bind (track (statement_after D stmt)) (\<lambda>_. StateRelMonad.ret x)))"

definition trace_statement_unit :: "'stmt \<Rightarrow> ('s,'tag,unit) programT \<Rightarrow> ('s,'tag,unit) programT" where
  "trace_statement_unit stmt body = StateRelMonad.bind (track (statement_before D stmt))
    (\<lambda>_. StateRelMonad.bind body (\<lambda>_. track (statement_after D stmt)))"

definition statement_snapshot :: "'stmt \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('tag,'s) TraceBasic.TR \<Rightarrow> bool" where
  "statement_snapshot stmt P tr \<longleftrightarrow> tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (statement_after D stmt) P))"

definition statement_before_snapshot :: "'stmt \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('tag,'s) TraceBasic.TR \<Rightarrow> bool" where
  "statement_before_snapshot stmt P tr \<longleftrightarrow> tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (statement_before D stmt) P))"

definition statement_trace_implies :: "'stmt \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('tag,'s) TraceBasic.TR \<Rightarrow> bool" where
  "statement_trace_implies stmt P Q tr \<longleftrightarrow>
    (statement_before_snapshot stmt P tr \<longrightarrow> statement_snapshot stmt Q tr)"

definition statement_snapshot_current :: "'stmt \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> ('tag,'s) TraceBasic.TR \<Rightarrow> bool" where
  "statement_snapshot_current stmt P s tr \<longleftrightarrow> statement_snapshot stmt P tr \<and> P s"

lemma statement_snapshot_app:
  "statement_snapshot stmt P tr \<Longrightarrow> statement_snapshot stmt P (tr@[(t,s)])"
  unfolding statement_snapshot_def by (simp add: app_have_atom)

lemma statement_before_snapshot_app:
  "statement_before_snapshot stmt P tr \<Longrightarrow> statement_before_snapshot stmt P (tr@[(t,s)])"
  unfolding statement_before_snapshot_def by (simp add: app_have_atom)

lemma statement_snapshot_app_two:
  "statement_snapshot stmt P tr \<Longrightarrow> statement_snapshot stmt P ((tr@[(t1,s1)])@[(t2,s2)])"
  by (intro statement_snapshot_app)

lemma statement_after_records_snapshot:
  "P s \<Longrightarrow> Hoare (\<lambda>x. x=(s,tr)) (track (statement_after D stmt))
    (\<lambda>_ (s',tr'). statement_snapshot_current stmt P s' tr')"
  unfolding Hoare_def track_def Gupdate_def track_f_def statement_snapshot_current_def statement_snapshot_def
  by (auto simp: app_last_have_atom tsAtom_def split: prod.splits)

lemma trace_statement_unit_run:
  "trace_statement_unit stmt (liftG body) (s,tr) r (s',tr') \<longleftrightarrow>
    body s () s' \<and> tr'=tr@[(statement_before D stmt,s),(statement_after D stmt,s')]"
  unfolding trace_statement_unit_def StateRelMonad.bind_def track_def Gupdate_def track_f_def liftG_def
  by (auto split: prod.splits)

lemma trace_statement_records_snapshots:
  assumes body: "Hoare P body (\<lambda>_. Q)"
  shows "Hoare (\<lambda>(s,_). P s) (trace_statement_unit stmt (liftG body))
    (\<lambda>_ (s,tr). statement_before_snapshot stmt P tr \<and> statement_snapshot_current stmt Q s tr)"
proof -
  have before: "statement_before_snapshot stmt P (tr@[(statement_before D stmt,s),(statement_after D stmt,s')])"
    if "P s" for tr s s'
    using that unfolding statement_before_snapshot_def last_satisfy_def have_def lift_def tsAtom_def
    by (intro exI[where x="length tr+1"]) (simp add: nth_append)
  have after: "statement_snapshot stmt Q (tr@[(statement_before D stmt,s),(statement_after D stmt,s')])"
    if "Q s'" for tr s s'
    using that unfolding statement_snapshot_def last_satisfy_def have_def lift_def tsAtom_def
    by (intro exI[where x="length tr+2"]) (simp add: nth_append)
  show ?thesis using body before after
    unfolding Hoare_def statement_snapshot_current_def
    by (auto simp: trace_statement_unit_run split: prod.splits)
qed

lemma Gequiv_trace_statement_unit:
  "Gequiv body (trace_statement_unit stmt (liftG body))"
  unfolding Gequiv_def by (auto simp: trace_statement_unit_run)

theorem Hoare_trace_statement_implies:
  "Hoare P body (\<lambda>_. Q) \<Longrightarrow>
    Hoare (\<lambda>(s,_). P s) (trace_statement_unit stmt (liftG body))
      (\<lambda>_ (_,tr). statement_trace_implies stmt P Q tr)"
  using trace_statement_records_snapshots
  unfolding Hoare_def statement_trace_implies_def statement_snapshot_current_def by blast

end

context StatementTrace
begin

lemma trace_statement_no_matching_before:
  "Hoare (\<lambda>(s,tr). \<not> P s \<and> tr=[]) (trace_statement_unit stmt (liftG body))
    (\<lambda>_ (_,tr). \<not> statement_before_snapshot stmt P tr)"
  unfolding Hoare_def statement_before_snapshot_def
  by (auto simp: trace_statement_unit_run last_satisfy_def have_def lift_def tsAtom_def
    less_Suc_eq le_Suc_eq statement_before_after_disjoint split: prod.splits)

theorem Hoare_trace_statement_implies_empty:
  assumes body: "Hoare P body (\<lambda>_. Q)"
  shows "Hoare (\<lambda>(_,tr). tr=[]) (trace_statement_unit stmt (liftG body))
    (\<lambda>_ (_,tr). statement_trace_implies stmt P Q tr)"
  using trace_statement_no_matching_before[where P=P and stmt=stmt and body=body]
    Hoare_trace_statement_implies[OF body, where stmt=stmt]
  unfolding Hoare_def statement_trace_implies_def
  by (auto split: prod.splits; blast)

end

unbundle no trace_syntax

end
