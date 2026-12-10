theory SeparationAlgebra
  imports
    "../SeparationLogicSyntax"
    "../../lib/SoftType"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/Model/SeparationAlgebra.v
  Rocq SHA-256: 2DE5077ECD3DCA3A3523473FDFA1FF44369475E91A4FA5DE133F2B9062FBFCAF
  Lean: Lean/unifysl/Unifysl/SeparationLogic/Model/SeparationAlgebra.lean
  Lean SHA-256: 35DE0B5B5BDA2E87FF5E33481AD999F661004CF3520F2C998363DC87B2A94F4E

  Join remains a ternary relation.  SeparationAlgebra contains exactly the
  two source algebra laws; UnitJoinRelation contains exactly the two unit
  laws.  Neither determinism nor uniqueness of units is assumed.
\<close>

locale Join =
  fixes join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
begin

definition unit_element :: "'w \<Rightarrow> bool" where
  "unit_element e \<longleftrightarrow> (\<forall>n n'. join e n n' \<longrightarrow> n = n')"

end

locale SeparationAlgebra = Join join
  for join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes join_comm:
      "\<And>m1 m2 m. join m1 m2 m \<Longrightarrow> join m2 m1 m"
    and join_assoc:
      "\<And>mx my mz mxy mxyz. join mx my mxy \<Longrightarrow> join mxy mz mxyz \<Longrightarrow>
        \<exists>myz. join my mz myz \<and> join mx myz mxyz"

text \<open>
  A Rocq carrier such as @{text "Kworlds M"} is represented by a soft type.
  The carrier-relative locale deliberately states the same two laws for the
  restricted relation; it says nothing about @{term join} outside @{term W}.
\<close>

locale SeparationAlgebra_on =
  SeparationAlgebra "join_on W join"
  for W :: "'w soft_type"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"

locale Unit =
  fixes is_unit :: "'w \<Rightarrow> bool"

definition unit_on ::
  "'w soft_type \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool" where
  "unit_on W U u \<longleftrightarrow> u \<in> W \<and> U u"

lemma unit_on_iff [simp]:
  "unit_on W U u \<longleftrightarrow> u \<in> W \<and> U u"
  unfolding unit_on_def by simp

lemma unit_on_UNIV [simp]: "unit_on UNIV U = U"
  by (rule ext) simp

locale UnitJoinRelation = Unit is_unit + Join join
  for is_unit :: "'w \<Rightarrow> bool"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" +
  assumes unit_join:
      "\<And>n. \<exists>u. is_unit u \<and> join n u n"
    and unit_spec:
      "\<And>n m u. is_unit u \<Longrightarrow> join n u m \<Longrightarrow> n = m"

locale UnitJoinRelation_on =
  fixes W :: "'w soft_type"
    and is_unit :: "'w \<Rightarrow> bool"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
  assumes unit_join:
      "\<And>n. n \<in> W \<Longrightarrow> \<exists>u. unit_on W is_unit u \<and> join_on W join n u n"
    and unit_spec:
      "\<And>n m u. unit_on W is_unit u \<Longrightarrow>
        join_on W join n u m \<Longrightarrow> n = m"

end
