theory EmpSemantics
  imports "../Model/OrderedSA"
begin

text \<open>
  Rocq: Rocq/unifysl/SeparationLogic/Semantics/EmpSemantics.v
  Rocq SHA-256: A9346A76905EEA3417545C7B9090A822CA6B218FAD0D229B2724D7462B97C47F
  Lean: Lean/unifysl/Unifysl/SeparationLogic/Semantics/EmpSemantics.lean
  Lean SHA-256: 61E67224F915FC1E7ACBD837B246F659AAF7DA22838998F97C7F9C76B960ECFB

  The Rocq module qualifier is retained in the Isabelle constant name so it
  remains distinct from the later EmpSemantics proof-language locale.
\<close>

definition EmpSemantics_emp :: "('w \<Rightarrow> bool) \<Rightarrow> 'w set" where
  "EmpSemantics_emp U = {w. U w}"

locale EmpSemantics = Unit is_unit
  for is_unit :: "'w \<Rightarrow> bool"
begin

definition emp :: "'w set" where
  "emp = EmpSemantics_emp is_unit"

end

definition EmpSemantics_emp_on ::
  "'w soft_type \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w set" where
  "EmpSemantics_emp_on W U = W \<inter> EmpSemantics_emp U"

lemma EmpSemantics_emp_on_iff [simp]:
  "w \<in> EmpSemantics_emp_on W U \<longleftrightarrow> w \<in> W \<and> U w"
  unfolding EmpSemantics_emp_on_def EmpSemantics_emp_def by simp

lemma EmpSemantics_emp_on_UNIV [simp]:
  "EmpSemantics_emp_on UNIV U = EmpSemantics_emp U"
  unfolding EmpSemantics_emp_on_def by simp

lemma EmpSemantics_emp_on_subset:
  "EmpSemantics_emp_on W U \<subseteq> W"
  unfolding EmpSemantics_emp_on_def by simp

locale EmpSemantics_Relation = Relation R + EmpSemantics is_unit + Join join
  for R :: "'w Relation"
    and is_unit :: "'w \<Rightarrow> bool"
    and join :: "'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"

context EmpSemantics_Relation
begin

lemma emp_closed:
  assumes U: "UnitJoinOrderRelation R (is_unit :: 'w \<Rightarrow> bool)
    (join :: 'w \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool)"
  shows "upwards_closed_Kdenote (EmpSemantics_emp is_unit)"
proof -
  interpret U: UnitJoinOrderRelation R is_unit join by fact
  show ?thesis
    unfolding upwards_closed_Kdenote_def EmpSemantics_emp_def
    by (blast intro: U.mono_unit)
qed

end

lemma emp_closed_on:
  assumes U: "UnitJoinOrderRelation_on W R is_unit join"
  shows "upwards_closed_Kdenote_on W R (EmpSemantics_emp_on W is_unit)"
proof -
  interpret U: UnitJoinOrderRelation_on W R is_unit join by fact
  show ?thesis
    unfolding upwards_closed_Kdenote_on_def EmpSemantics_emp_on_def
      EmpSemantics_emp_def
    using U.mono_unit by auto
qed

definition EmpSemanticsMono_emp ::
  "'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w MonoEnsemble" where
  "EmpSemanticsMono_emp R U = EmpSemantics_emp U"

lemma EmpSemanticsMono_emp_valid:
  assumes U: "UnitJoinOrderRelation R is_unit join"
  shows "valid_MonoEnsemble UNIV R (EmpSemanticsMono_emp R is_unit)"
  unfolding EmpSemanticsMono_emp_def valid_MonoEnsemble_def
  using EmpSemantics_Relation.emp_closed[where R=R and is_unit=is_unit and join=join,
      OF U] by simp

definition EmpSemanticsMono_emp_on ::
  "'w soft_type \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow>
    'w MonoEnsemble" where
  "EmpSemanticsMono_emp_on W R U = EmpSemantics_emp_on W U"

lemma EmpSemanticsMono_emp_on_valid:
  assumes U: "UnitJoinOrderRelation_on W R is_unit join"
  shows "valid_MonoEnsemble W R (EmpSemanticsMono_emp_on W R is_unit)"
  unfolding EmpSemanticsMono_emp_on_def valid_MonoEnsemble_def
  by (rule emp_closed_on[OF U])

end
