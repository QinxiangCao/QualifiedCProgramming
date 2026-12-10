theory Bisimulation
  imports "./Relation_ext"
begin

text \<open>
  Rocq: Rocq/unifysl/lib/Bisimulation.v
  Rocq SHA-256: 0650FF3B5FBF571C80C0D6B8B4CC1929AE7140584EA4448AD61FEE4AA3D57AF0
  Lean: Lean/unifysl/Unifysl/Lib/Bisimulation.lean
  Lean SHA-256: 004DAD059DEDBC1ADB69345DAB6A57FEA295B59AB1900BF19EADCADA52326103
\<close>

definition bisimulation ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "bisimulation bis R \<longleftrightarrow>
    (\<forall>m n. bis m n \<longrightarrow>
      ((\<forall>m'. R m m' \<longrightarrow> (\<exists>n'. R n n' \<and> bis m' n')) \<and>
       (\<forall>n'. R n n' \<longrightarrow> (\<exists>m'. R m m' \<and> bis m' n'))))"

definition Bisimulation ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "Bisimulation bis R \<longleftrightarrow> bisimulation bis R"

lemma bis_l:
  "Bisimulation bis R \<Longrightarrow> bis m n \<Longrightarrow> R m m' \<Longrightarrow>
    \<exists>n'. R n n' \<and> bis m' n'"
  unfolding Bisimulation_def bisimulation_def by auto

lemma bis_r:
  "Bisimulation bis R \<Longrightarrow> bis m n \<Longrightarrow> R n n' \<Longrightarrow>
    \<exists>m'. R m m' \<and> bis m' n'"
  unfolding Bisimulation_def bisimulation_def by auto

lemma eq_bis: "Bisimulation (=) R"
  unfolding Bisimulation_def bisimulation_def by auto

lemma full_bis:
  "Serial R \<Longrightarrow> Bisimulation full_relation R"
  unfolding Serial_def serial_def Bisimulation_def bisimulation_def full_relation_def by blast

end
