theory TraceBasic
  imports GhostCode
begin

type_synonym ('t,'s) TR = "('t \<times> 's) list"
type_synonym ('s,'t,'a) programT = "('s,('t,'s) TR,'a) programG"

definition track_f :: "'t \<Rightarrow> 's \<Rightarrow> ('t,'s) TR \<Rightarrow> ('t,'s) TR \<Rightarrow> bool" where
  "track_f t s g1 g2 \<longleftrightarrow> g2 = g1 @ [(t,s)]"

definition track :: "'t \<Rightarrow> ('s,'t,unit) programT" where
  "track t = Gupdate (track_f t)"

lemma track_live: "Gupdate_live (track_f t)"
  unfolding Gupdate_live_def track_f_def by simp

lemma Hoare_track:
  "Hoare P (track t) (\<lambda>_ (s,tr). \<exists>tr'. tr = tr' @ [(t,s)] \<and> P (s,tr'))"
  unfolding Hoare_def track_def Gupdate_def track_f_def by auto

lemma Hoare_track_s:
  "Hoare (\<lambda>x. x = (s,tr)) (track t) (\<lambda>_ x. x = (s,tr @ [(t,s)]))"
  unfolding Hoare_def track_def Gupdate_def track_f_def by auto

lemma Hoare_track_inv:
  "(\<And>s tr. P (s,tr) \<Longrightarrow> P (s,tr @ [(t,s)])) \<Longrightarrow>
    Hoare P (track t) (\<lambda>_. P)"
  unfolding Hoare_def track_def Gupdate_def track_f_def by auto

type_synonym 's STR = "'s list"
type_synonym ('s,'a) programTS = "('s,'s TraceBasic.STR,'a) programG"

definition trackS_f :: "'s \<Rightarrow> 's TraceBasic.STR \<Rightarrow> 's TraceBasic.STR \<Rightarrow> bool" where
  "trackS_f s tr1 tr2 \<longleftrightarrow> tr2 = tr1 @ [s]"

definition trackS :: "('s,unit) programTS" where
  "trackS = Gupdate trackS_f"

lemma trackS_live: "Gupdate_live trackS_f"
  unfolding Gupdate_live_def trackS_f_def by simp

lemma Hoare_trackS:
  "Hoare P trackS (\<lambda>_ (s,tr). \<exists>tr'. tr = tr' @ [s] \<and> P (s,tr'))"
  unfolding Hoare_def trackS_def Gupdate_def trackS_f_def by auto

lemma Hoare_trackS_s:
  "Hoare (\<lambda>x. x = (s,tr)) trackS (\<lambda>_ x. x = (s,tr @ [s]))"
  unfolding Hoare_def trackS_def Gupdate_def trackS_f_def by auto

lemma Hoare_trackS_inv:
  "(\<And>s tr. P (s,tr) \<Longrightarrow> P (s,tr @ [s])) \<Longrightarrow> Hoare P trackS (\<lambda>_. P)"
  unfolding Hoare_def trackS_def Gupdate_def trackS_f_def by auto

method_setup source_track_unfold = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms track_def}))
\<close> "Expand tagged track without changing the selected ghost operation"
method_setup source_trackS_unfold = \<open>
  Scan.succeed (Monad_Methods.goal_method (K @{thms trackS_def}))
\<close> "Expand state-only track"
method Gequiv_autoT = (source_track_unfold, Gequiv_auto; (rule track_live)?)
method Gequiv_autoTS = (source_trackS_unfold, Gequiv_auto; (rule trackS_live)?)

end
