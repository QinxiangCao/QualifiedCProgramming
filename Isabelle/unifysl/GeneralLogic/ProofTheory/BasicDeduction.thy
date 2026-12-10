theory BasicDeduction
  imports
    "../Base"
    "../../lib/Equivalence_ext"
begin

unbundle proper_relation_syntax


text \<open>
  Rocq: Rocq/unifysl/GeneralLogic/ProofTheory/BasicDeduction.v
  Rocq SHA-256: 7A0E94DA3ED22176987D70F6F4F19D42A5FA751063A4F9C943A7F7562B2F633C
  Lean: Lean/unifysl/Unifysl/GeneralLogic/ProofTheory/BasicDeduction.lean
  Lean SHA-256: D8BA5056F7C43DC47B4F486145317D8E94F5D7719596862DDE7882CE9013DAA7
\<close>

locale BasicDeduction = Derivable1 derivable1
  for derivable1 :: "'e \<Rightarrow> 'e \<Rightarrow> bool" +
  assumes derivable1_refl: "\<And>x. (x |-- x)"
    and derivable1_trans:
      "\<And>x y z. (x |-- y) \<Longrightarrow> (y |-- z) \<Longrightarrow> (x |-- z)"

definition RewriteRelation :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "RewriteRelation R \<longleftrightarrow> True"

context BasicDeduction
begin

lemma Derivable_impp_rewrite: "RewriteRelation derivable1"
  by (simp add: RewriteRelation_def)

lemma derivable1_refl_instance: "Reflexive derivable1"
  unfolding Reflexive_def by (intro allI, rule derivable1_refl)

lemma derivable1_trans_instance: "Transitive derivable1"
  unfolding Transitive_def by (intro allI impI, blast intro: derivable1_trans)

lemma derivable1_proper_derivable1:
  "Proper ((\<lambda>x y. (y |-- x)) \<Rightarrow>\<^sub>r (derivable1 \<Rightarrow>\<^sub>r (\<longrightarrow>))) derivable1"
proof -
  have pointwise: "x2 |-- y2"
    if left: "x2 |-- x1"
    and right: "y1 |-- y2"
    and premise: "x1 |-- y1"
    for x2 x1 y1 y2 y
  proof -
    have "x1 |-- y2" by (rule derivable1_trans[OF premise right])
    then show ?thesis by (rule derivable1_trans[OF left])
  qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed


end

unbundle no proper_relation_syntax

end
