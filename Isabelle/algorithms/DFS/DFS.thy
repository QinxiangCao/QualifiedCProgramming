theory DFS
  imports "GraphLib.reachable_basic" "TraceLib.TraceRecur"
begin

type_synonym 'v St = "'v \<Rightarrow> bool"

locale DFS_Operations = Graph pg for pg :: "('g,'v,'e) graph_data" +
  fixes g :: 'g
begin

definition visit :: "'v \<Rightarrow> ('v St,unit) program" where
  "visit v = update' (\<lambda>s w. s w \<or> w=v)"

definition DFS_f :: "('v \<Rightarrow> ('v St,unit) program) \<Rightarrow> 'v \<Rightarrow> ('v St,unit) program" where
  "DFS_f W u = StateRelMonad.bind (visit u) (\<lambda>_.
    whileP (\<lambda>s. \<exists>v. step g u v \<and> \<not> s v)
      (StateRelMonad.bind (get (\<lambda>s v. step g u v \<and> \<not> s v)) W))"

definition DFS :: "'v \<Rightarrow> ('v St,unit) program" where
  "DFS u = SetsFixedpoints_Operations.Lfix Orderings.bot (\<lambda>T. SUP n. T n) DFS_f u"

lemma DFS_mono_cont: "native_cont DFS_f"
  unfolding DFS_f_def whileP_def whileP_f_def
  apply (rule native_pointwise)
  apply (rule native_bind)
   apply (rule native_const)
  apply (rule native_nested_Rec)
   apply native_cont_solver
  apply native_cont_solver
  done

lemma DFS_unfold: "DFS u = DFS_f DFS u"
  using fun_cong[OF native_Rec_unfold[OF DFS_mono_cont], of u]
  by (simp add: DFS_def[abs_def] SetsFixedpoints_Operations.Rec_def)

definition DFS_f' :: "('v \<Rightarrow> ('v St,'v Tag,unit) programT) \<Rightarrow> 'v \<Rightarrow> ('v St,'v Tag,unit) programT" where
  "DFS_f' W u = StateRelMonad.bind (liftG (visit u)) (\<lambda>_.
    whileP (\<lambda>(s,tr). \<exists>v. step g u v \<and> \<not> s v)
      (StateRelMonad.bind (liftG (get (\<lambda>s v. step g u v \<and> \<not> s v))) W))"

definition DFS' :: "'v \<Rightarrow> ('v St,'v Tag,unit) programT" where
  "DFS' = TraceRecur_Operations.trace_call DFS_f'"

lemma Gequiv_DFS: "Gequiv (DFS u) (DFS' u)"
  unfolding DFS_def DFS'_def TraceRecur_Operations.trace_call_def
  apply (fold StateRelBasic.SetsFixedpoints_Operations.Rec_def)
  apply (rule GhostCode.Gequiv_fix)
  subgoal for W W' a
    unfolding DFS_f_def DFS_f'_def TraceRecur_Operations.trace_call_f_def track_def
    apply (rule Gequiv_Gupdate_l)
     apply (rule Gequiv_Gupdate_r)
      apply (rule Gequiv_bind[OF Gequiv_liftG])
      apply (rule Gequiv_while)
      apply (rule Gequiv_bind[OF Gequiv_liftG])
      apply assumption
     apply (rule track_live)
    apply (rule track_live)
    done
  done

lemma DFS_keep_trace_inv: "TraceRecur_Operations.keep_trace_inv DFS_f'"
proof (unfold TraceRecur_Operations.keep_trace_inv_def, intro allI impI allI)
  fix W :: "'v \<Rightarrow> ('v St,'v Tag,unit) programT"
    and P :: "('v Tag,'v St) TR \<Rightarrow> bool" and a :: 'v
  assume IH: "\<forall>a. keepG P (W a)"
  have loop: "Hoare (\<lambda>(s,tr). P tr)
    (whileP (\<lambda>(s,tr). \<exists>v. step g a v \<and> \<not> s v)
      (StateRelMonad.bind (liftG (get (\<lambda>s v. step g a v \<and> \<not> s v))) W))
    (\<lambda>_ (s,tr). P tr \<and> \<not> (\<exists>v. step g a v \<and> \<not> s v))"
    apply (simp only: case_prod_unfold)
    apply (rule StateRelHoare.Hoare_whileP)
    using IH unfolding keepG_def Hoare_def StateRelMonad.bind_def liftG_def get_def
    by (auto split: prod.splits; blast)
  show "keepG P (DFS_f' W a)" using loop
    unfolding DFS_f'_def keepG_def Hoare_def StateRelMonad.bind_def liftG_def
    by (auto split: prod.splits; blast)
qed

lemma TraceCallDFS: "TraceCall DFS_f' DFS"
proof (unfold_locales)
  show "TraceRecur_Operations.keep_trace_inv DFS_f'" by (rule DFS_keep_trace_inv)
  show "\<And>a. Gequiv (DFS a) (TraceRecur_Operations.trace_call DFS_f' a)"
    by (rule Gequiv_DFS[unfolded DFS'_def])
qed

interpretation TraceCallDFS: TraceCall DFS_f' DFS by (rule TraceCallDFS)

lemma DFS_keep_visit: "Hoare (\<lambda>s. s v) (DFS u) (\<lambda>_ s. s v)"
  unfolding DFS_def
  apply (fold StateRelBasic.SetsFixedpoints_Operations.Rec_def)
proof (rule StateRelHoare.Hoare_fix[where P="\<lambda>_. \<lambda>s. s v" and Q="\<lambda>_ _. \<lambda>s. s v"])
  fix W :: "'v \<Rightarrow> ('v St,unit) program" and a :: 'v
  assume IH: "\<And>a. Hoare (\<lambda>s. s v) (W a) (\<lambda>_ s. s v)"
  have loop: "Hoare (\<lambda>s. s v)
    (whileP (\<lambda>s. \<exists>w. step g a w \<and> \<not> s w)
      (StateRelMonad.bind (get (\<lambda>s w. step g a w \<and> \<not> s w)) W))
    (\<lambda>_ s. s v \<and> \<not> (\<exists>w. step g a w \<and> \<not> s w))"
    apply (rule StateRelHoare.Hoare_whileP)
    using IH unfolding Hoare_def StateRelMonad.bind_def get_def by blast
  have V: "Hoare (\<lambda>s. s v) (visit a) (\<lambda>_ s. s v)"
    by (auto simp: Hoare_def visit_def update'_def update_def)
  have T: "Hoare (\<lambda>s. s v)
    (whileP (\<lambda>s. \<exists>w. step g a w \<and> \<not> s w)
      (StateRelMonad.bind (get (\<lambda>s w. step g a w \<and> \<not> s w)) W)) (\<lambda>_ s. s v)"
    using loop unfolding Hoare_def by blast
  show "Hoare (\<lambda>s. s v) (DFS_f W a) (\<lambda>_ s. s v)"
    unfolding DFS_f_def by (rule StateRelHoare.Hoare_bind[OF V]; rule T)
qed

definition neighbor_visit :: "'v \<Rightarrow> 'v St \<Rightarrow> bool" where
  "neighbor_visit u s \<longleftrightarrow> (\<forall>v. step g u v \<longrightarrow> s v)"

lemma isabelle_DFS_Rec: "DFS = function_Rec DFS_f"
  by (rule ext) (simp add: DFS_def StateRelBasic.SetsFixedpoints_Operations.Rec_def)

lemma isabelle_DFS_preservation_induction:
  fixes Pre :: "'v \<Rightarrow> 'v St \<Rightarrow> bool" and Post :: "'v \<Rightarrow> unit \<Rightarrow> 'v St \<Rightarrow> bool"
  assumes step: "\<And>W. (\<And>a v. Hoare (\<lambda>s. s v) (W a) (\<lambda>_ s. s v)) \<Longrightarrow>
    (\<And>a. Hoare (Pre a) (W a) (Post a)) \<Longrightarrow> (\<And>a. Hoare (Pre a) (DFS_f W a) (Post a))"
  shows "Hoare (Pre u) (DFS u) (Post u)"
proof -
  have K: "Hoare (\<lambda>s. s v) (((DFS_f ^^ n) Orderings.bot) a) (\<lambda>_ s. s v)" for n a v
    using DFS_keep_visit[of v a]
    unfolding isabelle_DFS_Rec Hoare_def function_Rec_native_iff by blast
  have I: "Hoare (Pre a) (((DFS_f ^^ n) Orderings.bot) a) (Post a)" for n a
  proof (induction n arbitrary: a)
    case 0 then show ?case by (simp add: Hoare_def bot_fun_def)
  next
    case (Suc n)
    have H: "Hoare (Pre a) (DFS_f ((DFS_f ^^ n) Orderings.bot) a) (Post a)"
      by (rule step; (rule K | rule Suc.IH))
    then show ?case by (simp add: bot_fun_def)
  qed
  show ?thesis using I unfolding isabelle_DFS_Rec Hoare_def function_Rec_native_iff by blast
qed

lemma DFS_visit_neighbor:
  "Hoare ATrue (DFS u) (\<lambda>_ s. s u \<and> neighbor_visit u s)"
proof (rule isabelle_DFS_preservation_induction[where Pre="\<lambda>_. ATrue" and Post="\<lambda>a _ s. s a \<and> neighbor_visit a s"])
  fix W :: "'v \<Rightarrow> ('v St,unit) program" and a :: 'v
  assume K: "\<And>a v. Hoare (\<lambda>s. s v) (W a) (\<lambda>_ s. s v)"
    and IH: "\<And>a. Hoare ATrue (W a) (\<lambda>_ s. s a \<and> neighbor_visit a s)"
  have loop: "Hoare (\<lambda>s. s a)
    (whileP (\<lambda>s. \<exists>v. step g a v \<and> \<not> s v)
      (StateRelMonad.bind (get (\<lambda>s v. step g a v \<and> \<not> s v)) W))
    (\<lambda>_ s. s a \<and> \<not> (\<exists>v. step g a v \<and> \<not> s v))"
    apply (rule StateRelHoare.Hoare_whileP)
    using K unfolding Hoare_def StateRelMonad.bind_def get_def by blast
  have V: "Hoare ATrue (visit a) (\<lambda>_ s. s a)"
    by (auto simp: Hoare_def ATrue_def visit_def update'_def update_def)
  have T: "Hoare (\<lambda>s. s a)
    (whileP (\<lambda>s. \<exists>v. step g a v \<and> \<not> s v)
      (StateRelMonad.bind (get (\<lambda>s v. step g a v \<and> \<not> s v)) W))
    (\<lambda>_ s. s a \<and> neighbor_visit a s)"
    using loop unfolding Hoare_def neighbor_visit_def by blast
  show "Hoare ATrue (DFS_f W a) (\<lambda>_ s. s a \<and> neighbor_visit a s)"
    unfolding DFS_f_def by (rule StateRelHoare.Hoare_bind[OF V]; rule T)
qed

lemma DFS_visit_self: "Hoare ATrue (DFS u) (\<lambda>_ s. s u)"
  using DFS_visit_neighbor[of u] unfolding Hoare_def by blast

definition visited_reachable :: "'v \<Rightarrow> 'v St \<Rightarrow> bool" where
  "visited_reachable u s \<longleftrightarrow> (\<forall>v. s v \<longrightarrow> reachable g u v)"

lemma visited_reachable_add:
  assumes "visited_reachable u s1" "reachable g u v" "s2=(\<lambda>w. s1 w \<or> w=v)"
  shows "visited_reachable u s2"
  using assms unfolding visited_reachable_def by auto

lemma DFS_visit_reachable:
  "Hoare (\<lambda>s. s=(\<lambda>_. False)) (DFS u) (\<lambda>_. visited_reachable u)"
proof -
  have H: "Hoare (\<lambda>s. reachable g u a \<and> visited_reachable u s) (DFS a) (\<lambda>_. visited_reachable u)" for a
    unfolding isabelle_DFS_Rec
  proof (rule StateRelHoare.Hoare_fix[where P="\<lambda>a s. reachable g u a \<and> visited_reachable u s" and Q="\<lambda>_ _. visited_reachable u"])
    fix W :: "'v \<Rightarrow> ('v St,unit) program" and a :: 'v
    assume IH: "\<And>a. Hoare (\<lambda>s. reachable g u a \<and> visited_reachable u s) (W a) (\<lambda>_. visited_reachable u)"
    have REACH: "reachable g u a \<Longrightarrow> step g a b \<Longrightarrow> reachable g u b" for b
      by (rule reachable_step_reachable)
    have loop: "Hoare (\<lambda>s. reachable g u a \<and> visited_reachable u s)
      (whileP (\<lambda>s. \<exists>v. step g a v \<and> \<not> s v)
        (StateRelMonad.bind (get (\<lambda>s v. step g a v \<and> \<not> s v)) W))
      (\<lambda>_ s. (reachable g u a \<and> visited_reachable u s) \<and> \<not> (\<exists>v. step g a v \<and> \<not> s v))"
      apply (rule StateRelHoare.Hoare_whileP)
      using IH REACH unfolding Hoare_def StateRelMonad.bind_def get_def by blast
    have V: "Hoare (\<lambda>s. reachable g u a \<and> visited_reachable u s) (visit a)
      (\<lambda>_ s. reachable g u a \<and> visited_reachable u s)"
      by (auto simp: Hoare_def visit_def update'_def update_def visited_reachable_def)
    have T: "Hoare (\<lambda>s. reachable g u a \<and> visited_reachable u s)
      (whileP (\<lambda>s. \<exists>v. step g a v \<and> \<not> s v)
        (StateRelMonad.bind (get (\<lambda>s v. step g a v \<and> \<not> s v)) W)) (\<lambda>_. visited_reachable u)"
      using loop unfolding Hoare_def by blast
    show "Hoare (\<lambda>s. reachable g u a \<and> visited_reachable u s) (DFS_f W a) (\<lambda>_. visited_reachable u)"
      unfolding DFS_f_def by (rule StateRelHoare.Hoare_bind[OF V]; rule T)
  qed
  show ?thesis using H[of u]
    unfolding Hoare_def visited_reachable_def reachable_def by auto
qed

unbundle trace_syntax

definition visited_in :: "'v St \<times> ('v Tag,'v St) TR \<Rightarrow> bool" where
  "visited_in = (\<lambda>(s,tr). \<forall>v. s v \<longrightarrow> (tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (t\<up> (In v)))))"

lemma DFS_visited_In:
  "Hoare (\<lambda>(s,tr). s=(\<lambda>_. False) \<and> tr=[]) (DFS' u)
    (\<lambda>_ (s,tr). s v \<longrightarrow> (tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (t\<up> (In v)))))"
proof -
  have H: "Hoare visited_in (DFS' u) (\<lambda>_. visited_in)"
    unfolding DFS'_def TraceRecur_Operations.trace_call_def
  proof (rule StateRelHoare.Hoare_fix[where P="\<lambda>_. visited_in" and Q="\<lambda>_ _. visited_in"])
    fix W :: "'v \<Rightarrow> ('v St,'v Tag,unit) programT" and a :: 'v
    assume IH: "\<And>a. Hoare visited_in (W a) (\<lambda>_. visited_in)"
    let ?J = "\<lambda>(s,tr). \<exists>old. visited_in (s,old) \<and> tr=old@[(In a,s)]"
    let ?C = "\<lambda>(s,tr). \<exists>v. step g a v \<and> \<not> s v"
    let ?B = "StateRelMonad.bind (liftG (get (\<lambda>s v. step g a v \<and> \<not> s v))) W"
    have ENTER: "Hoare visited_in (track (In a)) (\<lambda>_. ?J)"
      by (auto simp: Hoare_def track_def Gupdate_def track_f_def split: prod.splits)
    have V: "Hoare ?J (liftG (visit a)) (\<lambda>_. visited_in)"
      by (auto simp: Hoare_def liftG_def visit_def update'_def update_def visited_in_def
          app_have_atom singleton_have_atom tAtom_def split: prod.splits)
    have GET: "Hoare (\<lambda>st. ?C st \<and> visited_in st)
      (liftG (get (\<lambda>s v. step g a v \<and> \<not> s v))) (\<lambda>_. visited_in)"
      by (auto simp: Hoare_def liftG_def get_def split: prod.splits)
    have BODY: "Hoare (\<lambda>st. ?C st \<and> visited_in st) ?B (\<lambda>_. visited_in)"
      by (rule StateRelHoare.Hoare_bind[OF GET]; rule IH)
    have LOOP: "Hoare visited_in (whileP ?C ?B) (\<lambda>_. visited_in)"
      using StateRelHoare.Hoare_whileP[OF BODY] unfolding Hoare_def by blast
    have EXIT: "Hoare visited_in (track (Out a)) (\<lambda>_. visited_in)"
      by (rule TraceBasic.Hoare_track_inv) (auto simp: visited_in_def app_have_atom)
    show "Hoare visited_in (TraceRecur_Operations.trace_call_f DFS_f' W a) (\<lambda>_. visited_in)"
      unfolding TraceRecur_Operations.trace_call_f_def DFS_f'_def StateRelBasic.bind_assoc
      by (rule StateRelHoare.Hoare_bind[OF ENTER]; rule StateRelHoare.Hoare_bind[OF V];
          rule StateRelHoare.Hoare_bind[OF LOOP]; rule EXIT)
  qed
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq)
    show "\<And>st. (case st of (s,tr) \<Rightarrow> s=(\<lambda>_. False) \<and> tr=[]) \<Longrightarrow> visited_in st"
      by (auto simp: visited_in_def split: prod.splits)
    show "\<And>r st. visited_in st \<Longrightarrow>
      (case st of (s,tr) \<Rightarrow> s v \<longrightarrow> (tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (t\<up> (In v)))))"
      by (auto simp: visited_in_def split: prod.splits)
    show "Hoare visited_in (DFS' u) (\<lambda>_. visited_in)" by (rule H)
  qed
qed

lemma DFS_in_then_visited:
  "Hoare (\<lambda>(s,tr). tr=[]) (DFS' u)
    (\<lambda>_ (s,tr). TraceRecur_Assertion_Operations.trace_in_implies (\<lambda>_. ATrue) neighbor_visit v tr)"
  unfolding DFS'_def
  apply (rule TraceCallDFS.Hoare_trace_in_implies)
  using DFS_visit_neighbor unfolding Hoare_def by blast

definition visit_persist :: "'v \<Rightarrow> 'v St \<times> ('v Tag,'v St) TR \<Rightarrow> bool" where
  "visit_persist v = (\<lambda>(s,tr). (tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (s\<up> (\<lambda>s. s v)))) \<longrightarrow> s v)"

lemma visit_persist_track:
  "visit_persist v (s,tr) \<Longrightarrow> visit_persist v (s,tr@[(t,s)])"
  by (auto simp: visit_persist_def app_have_atom singleton_have_atom sAtom_def)

lemma DFS_visit_persist:
  "Hoare (\<lambda>(s,tr). s=(\<lambda>_. False) \<and> tr=[]) (DFS' u) (\<lambda>_. visit_persist v)"
proof -
  have H: "Hoare (visit_persist v) (DFS' u) (\<lambda>_. visit_persist v)"
    unfolding DFS'_def TraceRecur_Operations.trace_call_def
  proof (rule StateRelHoare.Hoare_fix[where P="\<lambda>_. visit_persist v" and Q="\<lambda>_ _. visit_persist v"])
    fix W :: "'v \<Rightarrow> ('v St,'v Tag,unit) programT" and a :: 'v
    assume IH: "\<And>a. Hoare (visit_persist v) (W a) (\<lambda>_. visit_persist v)"
    let ?C = "\<lambda>(s,tr). \<exists>w. step g a w \<and> \<not> s w"
    let ?B = "StateRelMonad.bind (liftG (get (\<lambda>s w. step g a w \<and> \<not> s w))) W"
    have TRACK: "Hoare (visit_persist v) (track t) (\<lambda>_. visit_persist v)" for t
      by (rule TraceBasic.Hoare_track_inv) (rule visit_persist_track)
    have V: "Hoare (visit_persist v) (liftG (visit a)) (\<lambda>_. visit_persist v)"
      by (auto simp: Hoare_def liftG_def visit_def update'_def update_def visit_persist_def split: prod.splits)
    have GET: "Hoare (\<lambda>st. ?C st \<and> visit_persist v st)
      (liftG (get (\<lambda>s w. step g a w \<and> \<not> s w))) (\<lambda>_. visit_persist v)"
      by (auto simp: Hoare_def liftG_def get_def split: prod.splits)
    have BODY: "Hoare (\<lambda>st. ?C st \<and> visit_persist v st) ?B (\<lambda>_. visit_persist v)"
      by (rule StateRelHoare.Hoare_bind[OF GET]; rule IH)
    have LOOP: "Hoare (visit_persist v) (whileP ?C ?B) (\<lambda>_. visit_persist v)"
      using StateRelHoare.Hoare_whileP[OF BODY] unfolding Hoare_def by blast
    show "Hoare (visit_persist v) (TraceRecur_Operations.trace_call_f DFS_f' W a) (\<lambda>_. visit_persist v)"
      unfolding TraceRecur_Operations.trace_call_f_def DFS_f'_def StateRelBasic.bind_assoc
      by (rule StateRelHoare.Hoare_bind[OF TRACK]; rule StateRelHoare.Hoare_bind[OF V];
          rule StateRelHoare.Hoare_bind[OF LOOP]; rule TRACK)
  qed
  show ?thesis
  proof (rule StateRelHoare.Hoare_conseq_pre)
    show "\<And>st. (case st of (s,tr) \<Rightarrow> s=(\<lambda>_. False) \<and> tr=[]) \<Longrightarrow> visit_persist v st"
      by (auto simp: visit_persist_def not_nil_have split: prod.splits)
    show "Hoare (visit_persist v) (DFS' u) (\<lambda>_. visit_persist v)" by (rule H)
  qed
qed

lemma DFS_neighbor_visited':
  "Hoare (\<lambda>(s,tr). s=(\<lambda>_. False) \<and> tr=[]) (DFS' u)
    (\<lambda>_ (s,tr). s v \<longrightarrow> neighbor_visit v s)"
  unfolding Hoare_def
proof (intro allI impI)
  fix st en :: "'v St \<times> ('v Tag,'v St) TR" and r :: unit
  assume PRE: "(case st of (s,tr) \<Rightarrow> s=(\<lambda>_. False) \<and> tr=[])" and RUN: "DFS' u st r en"
  obtain s tr where EN: "en=(s,tr)" by (cases en) auto
  note APPLY = StateRelHoare.Hoare_def[THEN iffD1, rule_format]
  have INR: "(case en of (s,tr) \<Rightarrow> s v \<longrightarrow> (tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (t\<up> (In v)))))"
    by (rule APPLY[OF DFS_visited_In[where u=u and v=v] PRE RUN])
  have IN: "s v \<Longrightarrow> tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (t\<up> (In v)))"
    using INR unfolding EN by simp
  have NIL: "(case st of (s,tr) \<Rightarrow> tr=[])" using PRE by (cases st) auto
  have TR: "(case en of (s,tr) \<Rightarrow> TraceRecur_Assertion_Operations.trace_in_implies (\<lambda>_. ATrue) neighbor_visit v tr)"
    by (rule APPLY[OF DFS_in_then_visited[where u=u and v=v] NIL RUN])
  have T: "TraceRecur_Assertion_Operations.trace_in_implies (\<lambda>_. ATrue) neighbor_visit v tr"
    using TR unfolding EN by simp
  have PERSIST: "visit_persist w (s,tr)" for w
    using APPLY[OF DFS_visit_persist[where u=u and v=w] PRE RUN] unfolding EN by simp
  have N: "neighbor_visit v s" if V: "s v"
    unfolding neighbor_visit_def
  proof (intro allI impI)
    fix w assume EDGE: "step g v w"
    have ENTER: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (In v) ATrue))"
      by (rule have_atom_conseq[OF _ IN[OF V]]) (auto simp: tAtom_def tsAtom_def ATrue_def split: prod.splits)
    have EXIT: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (ts\<up> (Out v) (neighbor_visit v)))"
      using T ENTER unfolding TraceRecur_Assertion_Operations.trace_in_implies_def by blast
    have NEIGHBOR: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (s\<up> (neighbor_visit v)))"
      by (rule have_tsatom_satom[OF EXIT])
    have VISITED: "tr \<Turnstile>\<^sub>t have (\<up>\<^sub>t (s\<up> (\<lambda>s. s w)))"
      by (rule have_atom_conseq[OF _ NEIGHBOR])
        (use EDGE in \<open>auto simp: sAtom_def neighbor_visit_def split: prod.splits\<close>)
    show "s w" using PERSIST[of w] VISITED unfolding visit_persist_def by simp
  qed
  show "(case en of (s,tr) \<Rightarrow> s v \<longrightarrow> neighbor_visit v s)" using N EN by simp
qed

theorem DFS_neighbor_visited:
  "Hoare (\<lambda>s. s=(\<lambda>_. False)) (DFS u) (\<lambda>_ s. \<forall>v. s v \<longrightarrow> neighbor_visit v s)"
  apply (rule StateRelHoare.Hoare_forall)
  subgoal for v
    apply (rule GhostCode.Hoare_fromG[OF Gequiv_DFS DFS_neighbor_visited'])
    by auto
  done

lemma path_exists_pair:
  assumes R: "reachable g v u" and PV: "P v" and NU: "\<not> P u"
  shows "\<exists>w z. reachable g v z \<and> step g z w \<and> P z \<and> \<not> P w"
  using R PV NU unfolding reachable_def
proof (induction rule: rtranclp_induct)
  case base then show ?case by simp
next
  case (step a b)
  show ?case
  proof (cases "P a")
    case True then show ?thesis using step.hyps step.prems by blast
  next
    case False then show ?thesis using step.IH step.prems by blast
  qed
qed

lemma pair_contra:
  assumes "reachable g v u" "s v" "\<not> s u" "\<forall>w. s w \<longrightarrow> neighbor_visit w s"
  shows False
  using path_exists_pair[OF assms(1-3)] assms(4) unfolding neighbor_visit_def by blast

theorem DFS_visited_reachable:
  "Hoare (\<lambda>s. s=(\<lambda>_. False)) (DFS v) (\<lambda>_ s. s u \<longleftrightarrow> reachable g v u)"
proof (unfold Hoare_def, intro allI impI)
  fix s1 s2 :: "'v St" and r :: unit
  assume PRE: "s1=(\<lambda>_. False)" and RUN: "DFS v s1 r s2"
  have SELF: "s2 v" using DFS_visit_self[of v] RUN unfolding Hoare_def ATrue_def by blast
  have REACH: "visited_reachable v s2"
    using DFS_visit_reachable[of v] PRE RUN unfolding Hoare_def by blast
  have CLOSED: "\<forall>w. s2 w \<longrightarrow> neighbor_visit w s2"
    using DFS_neighbor_visited[of v] PRE RUN unfolding Hoare_def by blast
  show "s2 u \<longleftrightarrow> reachable g v u"
    using REACH pair_contra[OF _ SELF _ CLOSED] unfolding visited_reachable_def by blast
qed

end

end
