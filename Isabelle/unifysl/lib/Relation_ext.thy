theory Relation_ext
  imports "./Unifysl_Coqlib" "Proper_Support.Proper_Relations"
begin

unbundle proper_relation_syntax


text \<open>
  Primary Rocq source: Rocq/unifysl/lib/Relation_ext.v
  Rocq SHA-256: 98ED0DBA8C1BAB87B5E17DFAF5819505B76A6021978DAF4B367AFEC7A9AA56B3
  Lean reference: Lean/unifysl/Unifysl/Lib/Relation_ext.lean
  Lean SHA-256: C4595E3E87AC921FBB1A6D3E5887963FCB1CDF8A346881A57B1330FF27B82D3E
  Rocq relation classes are propositions in HOL.  Source type-class instances
  are exported as named theorems, so several relations over one carrier remain
  possible without global Isabelle class instances.
\<close>

definition Reflexive :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "Reflexive R \<longleftrightarrow> (\<forall>x. R x x)"

definition Symmetric :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "Symmetric R \<longleftrightarrow> (\<forall>x y. R x y \<longrightarrow> R y x)"

definition Transitive :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "Transitive R \<longleftrightarrow> (\<forall>x y z. R x y \<longrightarrow> R y z \<longrightarrow> R x z)"

definition inclusion ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "inclusion R S \<longleftrightarrow> (\<forall>x y. R x y \<longrightarrow> S x y)"

definition same_relation ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "same_relation R S \<longleftrightarrow> inclusion R S \<and> inclusion S R"

definition relation_conjunction ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow>
    'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "relation_conjunction R S x y \<longleftrightarrow> R x y \<and> S x y"

definition relation_disjunction ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow>
    'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "relation_disjunction R S x y \<longleftrightarrow> R x y \<or> S x y"

definition pointwise_relation ::
  "('b \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "pointwise_relation R f g \<longleftrightarrow> (\<forall>x. R (f x) (g x))"

definition full_relation :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "full_relation _ _ \<longleftrightarrow> True"

bundle unifysl_relation_syntax begin
  notation respectful (infixr "\<Rightarrow>\<^sub>r" 55)
end

lemma inclusion_full_relation: "inclusion R full_relation"
  unfolding inclusion_def full_relation_def by blast

lemma same_relation_spec:
  "same_relation R S \<longleftrightarrow> (\<forall>x y. R x y \<longleftrightarrow> S x y)"
  unfolding same_relation_def inclusion_def by blast

lemma same_relation_Reflexive: "Reflexive same_relation"
  unfolding Reflexive_def same_relation_def inclusion_def by blast

lemma same_relation_Symmetric: "Symmetric same_relation"
  unfolding Symmetric_def same_relation_def by blast

lemma same_relation_Transitive: "Transitive same_relation"
  unfolding Transitive_def same_relation_def inclusion_def by blast

lemmas same_relation_Equivalence =
  same_relation_Reflexive same_relation_Symmetric same_relation_Transitive

lemma inclusion_proper:
  "Proper (same_relation \<Rightarrow>\<^sub>r (same_relation \<Rightarrow>\<^sub>r (\<lambda>P Q. P \<longleftrightarrow> Q))) inclusion"
  unfolding Proper_def respectful_def same_relation_def inclusion_def by blast

lemma app_same_relation:
  "same_relation R S \<Longrightarrow> (R x y \<longleftrightarrow> S x y)"
  unfolding same_relation_def inclusion_def by blast

inductive compond_relation ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow>
    'a \<Rightarrow> 'a \<Rightarrow> bool" for R S where
  compond_intro: "R x y \<Longrightarrow> S y z \<Longrightarrow> compond_relation R S x z"

lemma compond_relation_spec:
  "compond_relation R S x z \<Longrightarrow> \<exists>y. R x y \<and> S y z"
  by (erule compond_relation.cases) blast

lemma compond_relation_inclusion:
  assumes "inclusion R1 R2" "inclusion S1 S2"
  shows "inclusion (compond_relation R1 S1) (compond_relation R2 S2)"
  unfolding inclusion_def
proof (intro allI impI)
  fix x z
  assume h: "compond_relation R1 S1 x z"
  from h obtain y where hxy: "R1 x y" and hyz: "S1 y z"
    by (cases rule: compond_relation.cases) simp
  have "R2 x y"
    using assms(1) hxy unfolding inclusion_def by auto
  moreover have "S2 y z"
    using assms(2) hyz unfolding inclusion_def by auto
  ultimately show "compond_relation R2 S2 x z"
    by (rule compond_relation.compond_intro)
qed

lemma compond_relation_proper:
  "Proper ((same_relation :: ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool) \<Rightarrow>\<^sub>r ((same_relation :: ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool) \<Rightarrow>\<^sub>r (same_relation :: ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool))) compond_relation"
  unfolding Proper_def respectful_def
proof (intro allI impI)
  fix R1 R2 S1 S2 :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assume hR: "same_relation R1 R2" and hS: "same_relation S1 S2"
  have R12: "inclusion R1 R2" and R21: "inclusion R2 R1"
    using hR unfolding same_relation_def by auto
  have S12: "inclusion S1 S2" and S21: "inclusion S2 S1"
    using hS unfolding same_relation_def by auto
  show "same_relation (compond_relation R1 S1) (compond_relation R2 S2)"
    unfolding same_relation_def
    using compond_relation_inclusion[OF R12 S12]
      compond_relation_inclusion[OF R21 S21] by auto
qed

lemma compond_assoc:
  "same_relation (compond_relation (compond_relation R S) T)
    (compond_relation R (compond_relation S T))"
  unfolding same_relation_def inclusion_def
proof (intro conjI allI impI)
  fix x z
  assume h: "compond_relation (compond_relation R S) T x z"
  from h obtain u where xu: "compond_relation R S x u" and uz: "T u z"
    by (cases rule: compond_relation.cases) simp
  from xu obtain y where hxy: "R x y" and hyu: "S y u"
    by (cases rule: compond_relation.cases) simp
  have hyz: "compond_relation S T y z"
    using hyu uz
    by (rule compond_relation.compond_intro[where R=S and S=T and x=y and y=u and z=z])
  show "compond_relation R (compond_relation S T) x z"
    using hxy hyz
    by (rule compond_relation.compond_intro
      [where R=R and S="compond_relation S T" and x=x and y=y and z=z])
next
  fix x z
  assume h: "compond_relation R (compond_relation S T) x z"
  from h obtain y where xy: "R x y" and yz: "compond_relation S T y z"
    by (cases rule: compond_relation.cases) simp
  from yz obtain u where hyu: "S y u" and huz: "T u z"
    by (cases rule: compond_relation.cases) simp
  have hxu: "compond_relation R S x u"
    using xy hyu
    by (rule compond_relation.compond_intro[where R=R and S=S and x=x and y=y and z=u])
  show "compond_relation (compond_relation R S) T x z"
    using hxu huz
    by (rule compond_relation.compond_intro
      [where R="compond_relation R S" and S=T and x=x and y=u and z=z])
qed

lemma compond_eq_right:
  "same_relation (compond_relation R (=)) R"
  unfolding same_relation_def inclusion_def
  by (auto elim: compond_relation.cases intro: compond_relation.compond_intro)

lemma compond_eq_left:
  "same_relation (compond_relation (=) R) R"
  unfolding same_relation_def inclusion_def
  by (auto elim: compond_relation.cases intro: compond_relation.compond_intro)

lemma relation_conjunction_inclusion:
  "inclusion R1 R2 \<Longrightarrow> inclusion S1 S2 \<Longrightarrow>
    inclusion (relation_conjunction R1 S1) (relation_conjunction R2 S2)"
  unfolding inclusion_def relation_conjunction_def by blast

lemma relation_conjunction_proper:
  "Proper ((same_relation :: ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool) \<Rightarrow>\<^sub>r ((same_relation :: ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool) \<Rightarrow>\<^sub>r (same_relation :: ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool))) relation_conjunction"
  unfolding Proper_def respectful_def
proof (intro allI impI)
  fix R1 R2 S1 S2 :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assume hR: "same_relation R1 R2" and hS: "same_relation S1 S2"
  have R12: "inclusion R1 R2" and R21: "inclusion R2 R1"
    using hR unfolding same_relation_def by auto
  have S12: "inclusion S1 S2" and S21: "inclusion S2 S1"
    using hS unfolding same_relation_def by auto
  show "same_relation (relation_conjunction R1 S1) (relation_conjunction R2 S2)"
    unfolding same_relation_def
    using relation_conjunction_inclusion[OF R12 S12]
      relation_conjunction_inclusion[OF R21 S21] by auto
qed

lemma relation_conjunction_iff:
  "relation_conjunction R S x y \<longleftrightarrow> R x y \<and> S x y"
  by (simp add: relation_conjunction_def)

lemma relation_disjunction_iff:
  "relation_disjunction R S x y \<longleftrightarrow> R x y \<or> S x y"
  by (simp add: relation_disjunction_def)

lemma relation_disjunction_inclusion_left:
  "inclusion R (relation_disjunction R S)"
  unfolding inclusion_def relation_disjunction_def by blast

lemma relation_disjunction_inclusion_right:
  "inclusion S (relation_disjunction R S)"
  unfolding inclusion_def relation_disjunction_def by blast

definition respectful_relation ::
  "('a \<Rightarrow> 'b) \<Rightarrow> ('b \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "respectful_relation f R x y \<longleftrightarrow> R (f x) (f y)"

definition fst_relation ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<times> 'b) \<Rightarrow> ('a \<times> 'b) \<Rightarrow> bool" where
  "fst_relation R = respectful_relation fst R"

definition snd_relation ::
  "('b \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> ('a \<times> 'b) \<Rightarrow> ('a \<times> 'b) \<Rightarrow> bool" where
  "snd_relation R = respectful_relation snd R"

lemma respectful_relation_proper:
  "Proper (same_relation \<Rightarrow>\<^sub>r same_relation) (respectful_relation f)"
  unfolding Proper_def respectful_def same_relation_def inclusion_def respectful_relation_def by blast

lemma respectful_compond_relation:
  "inclusion (compond_relation (respectful_relation f R) (respectful_relation f S))
    (respectful_relation f (compond_relation R S))"
  unfolding inclusion_def respectful_relation_def
  by (auto elim: compond_relation.cases intro: compond_relation.compond_intro)

definition partial_functional :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "partial_functional R \<longleftrightarrow> (\<forall>m n n'. R m n \<longrightarrow> R m n' \<longrightarrow> n = n')"

definition PartialFunctional :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "PartialFunctional R \<longleftrightarrow> partial_functional R"

definition functional :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "functional R \<longleftrightarrow> (\<forall>m. \<exists>n. \<forall>n'. R m n' \<longleftrightarrow> n' = n)"

definition Functional :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "Functional R \<longleftrightarrow> functional R"

definition serial :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "serial R \<longleftrightarrow> (\<forall>m. \<exists>n. R m n)"

definition Serial :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "Serial R \<longleftrightarrow> serial R"

lemma function_Functional: "Functional (\<lambda>a b. f a = b)"
  unfolding Functional_def functional_def by blast

lemma SerialPartialFunctional_Functional:
  "Serial R \<Longrightarrow> PartialFunctional R \<Longrightarrow> Functional R"
  unfolding Serial_def serial_def PartialFunctional_def partial_functional_def
    Functional_def functional_def by blast

lemma Functional_PartialFunctional:
  "Functional R \<Longrightarrow> PartialFunctional R"
proof -
  assume h: "Functional R"
  show "PartialFunctional R"
    unfolding PartialFunctional_def partial_functional_def
  proof (intro allI impI)
    fix m n n'
    assume hmn: "R m n" and hmn': "R m n'"
    from h obtain u where hu: "\<forall>v. R m v \<longleftrightarrow> v = u"
      unfolding Functional_def functional_def by auto
    have "n = u" using hu hmn by auto
    moreover have "n' = u" using hu hmn' by auto
    ultimately show "n = n'" by simp
  qed
qed

lemma Functional_Serial: "Functional R \<Longrightarrow> Serial R"
  unfolding Functional_def functional_def Serial_def serial_def by blast

definition Inclusion ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "Inclusion R S \<longleftrightarrow> inclusion R S"

unbundle no proper_relation_syntax

end
