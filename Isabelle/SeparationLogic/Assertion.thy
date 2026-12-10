theory Assertion
  imports "./CommonAssertion"
begin

text \<open>Rocq SeparationLogic/Assertion.v. SL fixes the memory operations,
  but has no Arch parameter. Predicate/set and HOL nonempty-carrier conditions remain.\<close>
locale SL

context SL
begin
type_synonym model = mem
type_synonym expr = "model set"
definition join :: "SL.model \<Rightarrow> SL.model \<Rightarrow> SL.model \<Rightarrow> bool" where
  "join = mem_join"
definition is_unit :: "SL.model \<Rightarrow> bool" where
  "is_unit = mem_empty"

sublocale names?: DerivedNamesSig join is_unit by unfold_locales


notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)
notation derivable1 (infix "|--" 70)
notation sepcon (infixl "\<star>\<^sub>p" 65)
theorem unit_join: "\<forall>n. \<exists>u. is_unit u \<and> join n u n"
  unfolding is_unit_def join_def by (metis empty_mem_empty mem_join_emp2)
theorem unit_spec:
  "is_unit u \<Longrightarrow> join n u m \<Longrightarrow> n = m"
  unfolding is_unit_def join_def by (rule mem_join_unit_spec)

text \<open>The next source Definitions return proofs, represented as theorems.\<close>
lemma join_comm: "join m1 m2 m \<Longrightarrow> join m2 m1 m"
  unfolding join_def by (rule mem_join_comm)
lemma join_assoc:
  "join mx my mxy \<Longrightarrow> join mxy mz mxyz \<Longrightarrow>
   \<exists>myz. join my mz myz \<and> join mx myz mxyz"
  unfolding join_def by (rule mem_join_assoc2)

sublocale rules?: demo932 join is_unit
  by unfold_locales (use unit_join unit_spec join_comm join_assoc in blast)+

definition mstore :: "addr \<Rightarrow> int \<Rightarrow> SL.expr" where
  "mstore p v = {m. \<exists>v'. Byte.eqm v v' \<and> m = single_byte_mem p v'}"
definition mstore_noninit :: "addr \<Rightarrow> SL.expr" where
  "mstore_noninit p = {m. m = single_Noninit_mem p \<or> (\<exists>v. m = single_byte_mem p v)}"

theorem mstore_mstore_noninit:
  "m \<in> mstore p v \<Longrightarrow> m \<in> mstore_noninit p"
  unfolding mstore_def mstore_noninit_def by blast
theorem mstore_eqm:
  "Byte.eqm v v' \<Longrightarrow> (mstore p v |-- mstore p v')"
  unfolding mstore_def derivable1_def using Byte.eqm_sym Byte.eqm_trans by blast
theorem dup_mstore_noninit:
  "(mstore_noninit p \<star>\<^sub>p mstore_noninit p) |-- (\<lceil>False\<rceil>\<^sub>p)"
proof (unfold derivable1_def sepcon_def coq_prop_def, intro allI impI)
  fix m
  assume "m \<in> {m. \<exists>a b. join a b m \<and>
      a \<in> mstore_noninit p \<and> b \<in> mstore_noninit p}"
  then obtain a b where hj: "mem_join a b m"
    and ha: "a \<in> mstore_noninit p" and hb: "b \<in> mstore_noninit p"
    unfolding join_def by blast
  from ha have hna: "a p \<noteq> Noperm"
    by (auto simp: mstore_noninit_def single_Noninit_mem_def single_byte_mem_def)
  from hb have hnb: "b p \<noteq> Noperm"
    by (auto simp: mstore_noninit_def single_Noninit_mem_def single_byte_mem_def)
  from hj hna hnb have False by (rule mem_join_nonempty_conflict)
  then show "m \<in> {m. False}" by simp
qed

sublocale signature?: SeparationLogicSig join is_unit mstore mstore_noninit
  by unfold_locales
     (use mstore_mstore_noninit mstore_eqm dup_mstore_noninit
       in \<open>auto simp: derivable1_def sepcon_def coq_prop_def\<close>)
end
end
