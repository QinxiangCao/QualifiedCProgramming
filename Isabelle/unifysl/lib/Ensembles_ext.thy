theory Ensembles_ext
  imports "./Relation_ext"
begin

unbundle proper_relation_syntax


(*
  Rocq: Rocq/unifysl/lib/Ensembles_ext.v
  Rocq SHA-256: 59C2AB29123F22169721CBEEFF91826219AA51A5EAB23DA787F190770C0A163D
  Lean: Lean/unifysl/Unifysl/Lib/Ensembles_ext.lean
  Lean SHA-256: 6DB1B014C8ADEAC7A40521EC38C2BE108F2D414A19848A6552906757427550FC

  Coq.Ensembles is represented by HOL sets.  The imported Coq constructors
  Full_set, Empty_set, Intersection, Union, Complement and Singleton map to
  UNIV, {}, intersection, union, set complement and singleton respectively.
*)

type_synonym 'a Ensemble = "'a set"

definition Included :: "'a Ensemble \<Rightarrow> 'a Ensemble \<Rightarrow> bool" where
  "Included P Q \<longleftrightarrow> P \<subseteq> Q"

definition Same_set :: "'a Ensemble \<Rightarrow> 'a Ensemble \<Rightarrow> bool" where
  "Same_set P Q \<longleftrightarrow> P = Q"

definition Disjoint :: "'a Ensemble \<Rightarrow> 'a Ensemble \<Rightarrow> bool" where
  "Disjoint P Q \<longleftrightarrow> P \<inter> Q = {}"

lemma Full_set_spec: "v \<in> (UNIV :: 'a set) \<longleftrightarrow> True" by simp
lemma Empty_set_spec: "v \<in> ({} :: 'a set) \<longleftrightarrow> False" by simp
lemma Intersection_spec: "v \<in> P \<inter> Q \<longleftrightarrow> v \<in> P \<and> v \<in> Q" by simp
lemma Union_spec: "v \<in> P \<union> Q \<longleftrightarrow> v \<in> P \<or> v \<in> Q" by simp

lemma Disjoint_spec:
  "Disjoint P Q \<longleftrightarrow> (\<forall>x. x \<in> P \<longrightarrow> x \<in> Q \<longrightarrow> False)"
  unfolding Disjoint_def by auto

lemma Singleton_spec: "y \<in> {x} \<longleftrightarrow> x = y" by auto

lemma Included_Full_set: "Included P (UNIV :: 'a set)"
  unfolding Included_def by simp

lemma Intersection_Complement:
  "Same_set (- P \<inter> - Q) (- (P \<union> Q))"
  unfolding Same_set_def by auto

lemmas Union_iff = Union_spec
lemmas Empty_set_iff = Empty_set_spec
lemmas Singleton_iff = Singleton_spec

lemma Same_set_refl: "Same_set S S" unfolding Same_set_def by simp
lemma Same_set_sym: "Same_set S1 S2 \<Longrightarrow> Same_set S2 S1"
  unfolding Same_set_def by simp
lemma Same_set_trans:
  "Same_set S1 S2 \<Longrightarrow> Same_set S2 S3 \<Longrightarrow> Same_set S1 S3"
  unfolding Same_set_def by simp

lemma Same_set_spec:
  "Same_set P Q \<longleftrightarrow> (\<forall>x. x \<in> P \<longleftrightarrow> x \<in> Q)"
  unfolding Same_set_def by auto

lemma Complement_Empty_set: "Same_set (- ({} :: 'a set)) UNIV"
  unfolding Same_set_def by simp

lemma Intersection_comm: "Same_set (P \<inter> Q) (Q \<inter> P)"
  unfolding Same_set_def by auto

lemma Intersection_assoc: "Same_set ((P \<inter> Q) \<inter> R) (P \<inter> (Q \<inter> R))"
  unfolding Same_set_def by auto

lemma Union_comm: "Same_set (P \<union> Q) (Q \<union> P)"
  unfolding Same_set_def by auto

lemma Union_assoc: "Same_set ((P \<union> Q) \<union> R) (P \<union> (Q \<union> R))"
  unfolding Same_set_def by auto

lemma Intersection_Union_distr_l:
  "Same_set ((Q \<union> R) \<inter> P) ((Q \<inter> P) \<union> (R \<inter> P))"
  unfolding Same_set_def by auto

lemma Intersection_Union_distr_r:
  "Same_set (P \<inter> (Q \<union> R)) ((P \<inter> Q) \<union> (P \<inter> R))"
  unfolding Same_set_def by auto

lemma Included_proper:
  "Proper (Same_set \<Rightarrow>\<^sub>r (Same_set \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) Included"
  unfolding Proper_def respectful_def Same_set_def by simp

lemma complement_proper:
  "Proper (Same_set \<Rightarrow>\<^sub>r Same_set) (\<lambda>P. - P)"
  unfolding Proper_def respectful_def Same_set_def by simp

lemma Union_proper:
  "Proper (Same_set \<Rightarrow>\<^sub>r (Same_set \<Rightarrow>\<^sub>r Same_set)) (\<union>)"
  unfolding Proper_def respectful_def Same_set_def by simp

lemma Disjoint_proper:
  "Proper (Same_set \<Rightarrow>\<^sub>r (Same_set \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) Disjoint"
  unfolding Proper_def respectful_def Same_set_def by simp

lemma Union_Included:
  "Included (P \<union> Q) R \<longleftrightarrow> Included P R \<and> Included Q R"
  unfolding Included_def by auto

lemma left_Included_Union: "Included P (P \<union> Q)"
  unfolding Included_def by auto

lemma right_Included_Union: "Included Q (P \<union> Q)"
  unfolding Included_def by auto

lemma Union_Empty_left: "Same_set ({} \<union> P) P"
  unfolding Same_set_def by simp

lemma Union_Empty_right: "Same_set (P \<union> {}) P"
  unfolding Same_set_def by simp

lemma Intersection_Full_left: "Same_set (UNIV \<inter> P) P"
  unfolding Same_set_def by simp

lemma Intersection_Full_right: "Same_set (P \<inter> UNIV) P"
  unfolding Same_set_def by simp

lemma Intersection_Empty_left: "Same_set ({} \<inter> P) ({} :: 'a set)"
  unfolding Same_set_def by simp

lemma Intersection_Empty_right: "Same_set (P \<inter> {}) ({} :: 'a set)"
  unfolding Same_set_def by simp

lemma Intersection_absort_right:
  "Included A B \<Longrightarrow> Same_set (A \<inter> B) A"
  unfolding Included_def Same_set_def by auto

lemma Intersection_absort_left:
  "Included B A \<Longrightarrow> Same_set (A \<inter> B) B"
  unfolding Included_def Same_set_def by auto

lemma Complement_Included_rev:
  "Included P Q \<Longrightarrow> Included (- Q) (- P)"
  unfolding Included_def by auto

lemma Intersection_proper:
  "Proper (Same_set \<Rightarrow>\<^sub>r (Same_set \<Rightarrow>\<^sub>r Same_set)) (\<inter>)"
  unfolding Proper_def respectful_def Same_set_def by simp

lemma Included_Disjoint:
  "Included P P' \<Longrightarrow> Included Q Q' \<Longrightarrow> Disjoint P' Q' \<Longrightarrow>
    Disjoint P Q"
  unfolding Included_def Disjoint_def by auto

lemma Union_left_Disjoint:
  "Disjoint (P \<union> Q) R \<longleftrightarrow> Disjoint P R \<and> Disjoint Q R"
  unfolding Disjoint_def by auto

lemma Union_right_Disjoint:
  "Disjoint R (P \<union> Q) \<longleftrightarrow> Disjoint R P \<and> Disjoint R Q"
  unfolding Disjoint_def by auto

lemma Included_Complement_Disjoint:
  "Included P (- Q) \<longleftrightarrow> Disjoint P Q"
  unfolding Included_def Disjoint_def by auto

lemma Disjoint_comm: "Disjoint P Q \<longleftrightarrow> Disjoint Q P"
  unfolding Disjoint_def by auto

lemma Disjoint_Empty_set_right: "Disjoint P ({} :: 'a set)"
  unfolding Disjoint_def by simp

lemma Disjoint_Empty_set_left: "Disjoint ({} :: 'a set) P"
  unfolding Disjoint_def by simp

lemma Included_trans:
  "Included P Q \<Longrightarrow> Included Q R \<Longrightarrow> Included P R"
  unfolding Included_def by auto

lemma Intersection1_Included:
  "Included P R \<Longrightarrow> Included (P \<inter> Q) R"
  unfolding Included_def by auto

lemma Intersection2_Included:
  "Included Q R \<Longrightarrow> Included (P \<inter> Q) R"
  unfolding Included_def by auto

lemma Included_refl: "Included P P"
  unfolding Included_def by simp

lemma app_same_set:
  "Same_set P Q \<Longrightarrow> (x \<in> P \<longleftrightarrow> x \<in> Q)"
  unfolding Same_set_def by simp

definition respectful_set :: "'b Ensemble \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'a Ensemble" where
  "respectful_set X f = {x. f x \<in> X}"

definition image_set :: "'a Ensemble \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'b Ensemble" where
  "image_set X f = f ` X"

lemma image_set_intro:
  "x \<in> X \<Longrightarrow> f x \<in> image_set X f"
  unfolding image_set_def by auto

lemma image_set_spec:
  "y \<in> image_set X f \<longleftrightarrow> (\<exists>x. x \<in> X \<and> y = f x)"
  unfolding image_set_def by auto

lemma respectful_set_proper:
  "Proper (Same_set \<Rightarrow>\<^sub>r ((pointwise_relation (=)) \<Rightarrow>\<^sub>r Same_set)) respectful_set"
  unfolding Proper_def respectful_def pointwise_relation_def Same_set_def respectful_set_def by auto

lemma image_set_proper2:
  "Proper (Same_set \<Rightarrow>\<^sub>r ((=) \<Rightarrow>\<^sub>r Same_set)) image_set"
  unfolding Proper_def respectful_def Same_set_def image_set_def by simp

lemma resp_Included:
  "Included X Y \<Longrightarrow> Included (respectful_set X f) (respectful_set Y f)"
  unfolding Included_def respectful_set_def by auto

lemma resp_Same_set:
  "Same_set X Y \<Longrightarrow> Same_set (respectful_set X f) (respectful_set Y f)"
  unfolding Same_set_def respectful_set_def by simp

lemma resp_Intersection:
  "Same_set (respectful_set (X \<inter> Y) f)
    (respectful_set X f \<inter> respectful_set Y f)"
  unfolding Same_set_def respectful_set_def by auto

lemma resp_Union:
  "Same_set (respectful_set (X \<union> Y) f)
    (respectful_set X f \<union> respectful_set Y f)"
  unfolding Same_set_def respectful_set_def by auto

lemma resp_Complement:
  "Same_set (respectful_set (- X) f) (- respectful_set X f)"
  unfolding Same_set_def respectful_set_def by auto

lemma resp_Disjoint:
  "Disjoint X Y \<Longrightarrow> Disjoint (respectful_set X f) (respectful_set Y f)"
  unfolding Disjoint_def respectful_set_def by auto

lemma resp_Empty:
  "Same_set (respectful_set ({} :: 'b set) f) ({} :: 'a set)"
  unfolding Same_set_def respectful_set_def by auto

lemma image_Included:
  "Included X Y \<Longrightarrow> Included (image_set X f) (image_set Y f)"
  unfolding Included_def image_set_def by auto

lemma image_Same_set:
  "Same_set X Y \<Longrightarrow> Same_set (image_set X f) (image_set Y f)"
  unfolding Same_set_def image_set_def by simp

lemma image_Intersection:
  "Included (image_set (X \<inter> Y) f) (image_set X f \<inter> image_set Y f)"
  unfolding Included_def image_set_def by auto

lemma image_Union:
  "Same_set (image_set (X \<union> Y) f) (image_set X f \<union> image_set Y f)"
  unfolding Same_set_def image_set_def by auto

lemma image_Disjoint_rev:
  "Disjoint (image_set X f) (image_set Y f) \<Longrightarrow> Disjoint X Y"
  unfolding Disjoint_def image_set_def by auto

lemma image_Empty:
  "Same_set (image_set ({} :: 'a set) f) ({} :: 'b set)"
  unfolding Same_set_def image_set_def by simp

lemma image_single:
  "Same_set (image_set {a} f) {f a}"
  unfolding Same_set_def image_set_def by simp

definition Countable_Union :: "(nat \<Rightarrow> 'a Ensemble) \<Rightarrow> 'a Ensemble" where
  "Countable_Union P = {x. \<exists>i. x \<in> P i}"

definition Non_Empty :: "'a Ensemble \<Rightarrow> bool" where
  "Non_Empty A \<longleftrightarrow> (\<exists>x. x \<in> A)"

fun Binart_set_list :: "'a Ensemble \<Rightarrow> 'a Ensemble \<Rightarrow> nat \<Rightarrow> 'a Ensemble" where
  "Binart_set_list A B 0 = A"
| "Binart_set_list A B (Suc 0) = B"
| "Binart_set_list A B (Suc (Suc n)) = {}"

lemma isabelle_Binart_set_list_member:
  "(\<exists>i. x \<in> Binart_set_list A B i) \<longleftrightarrow> x \<in> A \<or> x \<in> B"
proof
  assume "\<exists>i. x \<in> Binart_set_list A B i"
  then obtain i where xi: "x \<in> Binart_set_list A B i" by blast
  show "x \<in> A \<or> x \<in> B"
    using xi by (cases i; simp_all; rename_tac j; case_tac j; simp_all)
next
  assume "x \<in> A \<or> x \<in> B"
  then show "\<exists>i. x \<in> Binart_set_list A B i"
  proof
    assume xa: "x \<in> A"
    show ?thesis using xa by (intro exI[where x=0]) simp
  next
    assume xb: "x \<in> B"
    show ?thesis using xb by (intro exI[where x="Suc 0"]) simp
  qed
qed

lemma Union_is_Countable_Union:
  "Same_set (A \<union> B) (Countable_Union (Binart_set_list A B))"
  unfolding Same_set_def Countable_Union_def
  by (auto simp: isabelle_Binart_set_list_member)

lemma Intersection_is_Complement_Union:
  "Same_set (A \<inter> B) (- ((- A) \<union> (- B)))"
  unfolding Same_set_def by auto

unbundle no proper_relation_syntax

end
