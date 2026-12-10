theory SoftType
  imports Main
begin

text \<open>
  Isabelle support theory for the carrier-relative representation of the
  dependent fragments used by Unifysl.  This file has no Rocq counterpart:
  it records the typing information which CIC carries in its terms, but which
  would otherwise be erased by a plain HOL product or function type.

  A soft type is allowed to be empty.  No definition below observes a
  function or relation outside its declared carrier.
\<close>

type_synonym 'a soft_type = "'a set"
type_synonym ('i, 'a) type_family = "'i \<Rightarrow> 'a soft_type"

definition soft_typed :: "'a soft_type \<Rightarrow> 'a \<Rightarrow> bool" where
  "soft_typed A x \<longleftrightarrow> x \<in> A"

lemma soft_typed_iff [simp]: "soft_typed A x \<longleftrightarrow> x \<in> A"
  unfolding soft_typed_def by simp

definition soft_Pi ::
  "'i soft_type \<Rightarrow> ('i, 'a) type_family \<Rightarrow> ('i \<Rightarrow> 'a) soft_type" where
  "soft_Pi I A = {f. \<forall>i \<in> I. f i \<in> A i}"

lemma soft_Pi_iff [simp]:
  "f \<in> soft_Pi I A \<longleftrightarrow> (\<forall>i \<in> I. f i \<in> A i)"
  unfolding soft_Pi_def by simp

lemma soft_PiI:
  "(\<And>i. i \<in> I \<Longrightarrow> f i \<in> A i) \<Longrightarrow> f \<in> soft_Pi I A"
  by simp

lemma soft_PiD:
  "f \<in> soft_Pi I A \<Longrightarrow> i \<in> I \<Longrightarrow> f i \<in> A i"
  by simp

lemma soft_Pi_empty [simp]: "soft_Pi {} A = UNIV"
  by auto

lemma soft_Pi_UNIV [simp]: "soft_Pi UNIV (\<lambda>_. UNIV) = UNIV"
  by auto

definition soft_Sigma ::
  "'i soft_type \<Rightarrow> ('i, 'a) type_family \<Rightarrow> ('i \<times> 'a) soft_type" where
  "soft_Sigma I A = {(i, x). i \<in> I \<and> x \<in> A i}"

lemma soft_Sigma_iff [simp]:
  "p \<in> soft_Sigma I A \<longleftrightarrow> fst p \<in> I \<and> snd p \<in> A (fst p)"
  unfolding soft_Sigma_def by (cases p) auto

lemma soft_Sigma_pair_iff [simp]:
  "(i, x) \<in> soft_Sigma I A \<longleftrightarrow> i \<in> I \<and> x \<in> A i"
  by simp

lemma soft_SigmaI:
  "i \<in> I \<Longrightarrow> x \<in> A i \<Longrightarrow> (i, x) \<in> soft_Sigma I A"
  by simp

lemma soft_Sigma_indexD:
  "p \<in> soft_Sigma I A \<Longrightarrow> fst p \<in> I"
  by simp

lemma soft_Sigma_fiberD:
  "p \<in> soft_Sigma I A \<Longrightarrow> snd p \<in> A (fst p)"
  by simp

lemma soft_Sigma_empty_index [simp]: "soft_Sigma {} A = {}"
  by auto

lemma soft_Sigma_empty_fibers [simp]: "soft_Sigma I (\<lambda>_. {}) = {}"
  by auto

lemma soft_Sigma_UNIV [simp]: "soft_Sigma UNIV (\<lambda>_. UNIV) = UNIV"
  by auto

definition soft_eq_on ::
  "'i soft_type \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> bool" where
  "soft_eq_on I f g \<longleftrightarrow> (\<forall>i \<in> I. f i = g i)"

lemma soft_eq_on_iff [simp]:
  "soft_eq_on I f g \<longleftrightarrow> (\<forall>i \<in> I. f i = g i)"
  unfolding soft_eq_on_def by simp

lemma soft_eq_on_refl [simp]: "soft_eq_on I f f"
  by simp

lemma soft_eq_on_sym:
  "soft_eq_on I f g \<Longrightarrow> soft_eq_on I g f"
  by auto

lemma soft_eq_on_trans:
  "soft_eq_on I f g \<Longrightarrow> soft_eq_on I g h \<Longrightarrow> soft_eq_on I f h"
  by auto

lemma soft_eq_on_empty [simp]: "soft_eq_on {} f g"
  by simp

lemma soft_eq_on_UNIV [simp]: "soft_eq_on UNIV f g \<longleftrightarrow> f = g"
  unfolding soft_eq_on_def by (auto intro: ext)

lemma soft_Pi_cong:
  assumes "soft_eq_on I f g"
  shows "f \<in> soft_Pi I A \<longleftrightarrow> g \<in> soft_Pi I A"
  using assms by auto

definition rel_on ::
  "'a soft_type \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "rel_on W R x y \<longleftrightarrow> x \<in> W \<and> y \<in> W \<and> R x y"

lemma rel_on_iff [simp]:
  "rel_on W R x y \<longleftrightarrow> x \<in> W \<and> y \<in> W \<and> R x y"
  unfolding rel_on_def by simp

lemma rel_onI:
  "x \<in> W \<Longrightarrow> y \<in> W \<Longrightarrow> R x y \<Longrightarrow> rel_on W R x y"
  by simp

lemma rel_on_leftD: "rel_on W R x y \<Longrightarrow> x \<in> W"
  by simp

lemma rel_on_rightD: "rel_on W R x y \<Longrightarrow> y \<in> W"
  by simp

lemma rel_on_relationD: "rel_on W R x y \<Longrightarrow> R x y"
  by simp

lemma rel_on_empty [simp]: "rel_on {} R = (\<lambda>_ _. False)"
  by (rule ext)+ simp

lemma rel_on_UNIV [simp]: "rel_on UNIV R = R"
  by (rule ext)+ simp

lemma rel_on_idempotent [simp]: "rel_on W (rel_on W R) = rel_on W R"
  by (rule ext)+ auto

definition join_on ::
  "'a soft_type \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow>
    'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "join_on W J x y z \<longleftrightarrow>
    x \<in> W \<and> y \<in> W \<and> z \<in> W \<and> J x y z"

lemma join_on_iff [simp]:
  "join_on W J x y z \<longleftrightarrow>
    x \<in> W \<and> y \<in> W \<and> z \<in> W \<and> J x y z"
  unfolding join_on_def by simp

lemma join_onI:
  "x \<in> W \<Longrightarrow> y \<in> W \<Longrightarrow> z \<in> W \<Longrightarrow> J x y z \<Longrightarrow>
    join_on W J x y z"
  by simp

lemma join_on_leftD: "join_on W J x y z \<Longrightarrow> x \<in> W"
  by simp

lemma join_on_rightD: "join_on W J x y z \<Longrightarrow> y \<in> W"
  by simp

lemma join_on_resultD: "join_on W J x y z \<Longrightarrow> z \<in> W"
  by simp

lemma join_on_relationD: "join_on W J x y z \<Longrightarrow> J x y z"
  by simp

lemma join_on_empty [simp]: "join_on {} J = (\<lambda>_ _ _. False)"
  by (rule ext)+ simp

lemma join_on_UNIV [simp]: "join_on UNIV J = J"
  by (rule ext)+ simp

lemma join_on_idempotent [simp]: "join_on W (join_on W J) = join_on W J"
  by (rule ext)+ auto

definition valid_relation_on ::
  "'a soft_type \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool" where
  "valid_relation_on W R \<longleftrightarrow>
    (\<forall>x y. R x y \<longrightarrow> x \<in> W \<and> y \<in> W)"

lemma valid_relation_onI:
  "(\<And>x y. R x y \<Longrightarrow> x \<in> W \<and> y \<in> W) \<Longrightarrow>
    valid_relation_on W R"
  unfolding valid_relation_on_def by blast

lemma valid_relation_onD:
  "valid_relation_on W R \<Longrightarrow> R x y \<Longrightarrow> x \<in> W \<and> y \<in> W"
  unfolding valid_relation_on_def by blast

lemma valid_relation_on_rel_on [simp]: "valid_relation_on W (rel_on W R)"
  unfolding valid_relation_on_def by simp

lemma valid_relation_on_UNIV [simp]: "valid_relation_on UNIV R"
  unfolding valid_relation_on_def by simp

lemma valid_relation_on_iff_restrict:
  "valid_relation_on W R \<longleftrightarrow> rel_on W R = R"
proof
  assume valid: "valid_relation_on W R"
  show "rel_on W R = R"
    using valid unfolding valid_relation_on_def
    by (intro ext) auto
next
  assume restrict: "rel_on W R = R"
  show "valid_relation_on W R"
    unfolding valid_relation_on_def
  proof (intro allI impI)
    fix x y
    assume "R x y"
    with restrict have "rel_on W R x y"
      by (metis fun_cong)
    then show "x \<in> W \<and> y \<in> W" by simp
  qed
qed

definition valid_injection_on ::
  "'a soft_type \<Rightarrow> 'b soft_type \<Rightarrow>
    ('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> bool" where
  "valid_injection_on A B R \<longleftrightarrow>
    (\<forall>a b. R a b \<longrightarrow> a \<in> A \<and> b \<in> B) \<and>
    (\<forall>a \<in> A. \<exists>b \<in> B. R a b) \<and>
    (\<forall>a \<in> A. \<forall>b1 \<in> B. \<forall>b2 \<in> B.
      R a b1 \<longrightarrow> R a b2 \<longrightarrow> b1 = b2) \<and>
    (\<forall>a1 \<in> A. \<forall>a2 \<in> A. \<forall>b \<in> B.
      R a1 b \<longrightarrow> R a2 b \<longrightarrow> a1 = a2)"

lemma valid_injection_onI:
  assumes relation: "\<And>a b. R a b \<Longrightarrow> a \<in> A \<and> b \<in> B"
    and image: "\<And>a. a \<in> A \<Longrightarrow> \<exists>b \<in> B. R a b"
    and functional:
      "\<And>a b1 b2. a \<in> A \<Longrightarrow> b1 \<in> B \<Longrightarrow> b2 \<in> B \<Longrightarrow>
        R a b1 \<Longrightarrow> R a b2 \<Longrightarrow> b1 = b2"
    and injective:
      "\<And>a1 a2 b. a1 \<in> A \<Longrightarrow> a2 \<in> A \<Longrightarrow> b \<in> B \<Longrightarrow>
        R a1 b \<Longrightarrow> R a2 b \<Longrightarrow> a1 = a2"
  shows "valid_injection_on A B R"
  unfolding valid_injection_on_def
  using assms by blast

lemma valid_injection_on_relationD:
  "valid_injection_on A B R \<Longrightarrow> R a b \<Longrightarrow> a \<in> A \<and> b \<in> B"
  unfolding valid_injection_on_def by blast

lemma valid_injection_on_imageD:
  "valid_injection_on A B R \<Longrightarrow> a \<in> A \<Longrightarrow> \<exists>b \<in> B. R a b"
  unfolding valid_injection_on_def by blast

lemma valid_injection_on_functionalD:
  assumes "valid_injection_on A B R" "a \<in> A" "b1 \<in> B" "b2 \<in> B"
    "R a b1" "R a b2"
  shows "b1 = b2"
  using assms unfolding valid_injection_on_def by blast

lemma valid_injection_on_injectiveD:
  assumes "valid_injection_on A B R" "a1 \<in> A" "a2 \<in> A" "b \<in> B"
    "R a1 b" "R a2 b"
  shows "a1 = a2"
  using assms unfolding valid_injection_on_def by blast

lemma valid_injection_on_empty:
  "valid_injection_on {} B (\<lambda>_ _. False)"
  unfolding valid_injection_on_def by simp

end
