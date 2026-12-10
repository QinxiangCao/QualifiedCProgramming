theory Feq
  imports "./Axioms"
begin

definition f_eq_dep :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "f_eq_dep f g \<longleftrightarrow> (\<forall>x. f x = g x)"

lemma f_eq_dep_refl [simp]: "f_eq_dep f f"
  by (simp add: f_eq_dep_def)

lemma f_eq_dep_symm: "f_eq_dep f g \<Longrightarrow> f_eq_dep g f"
  by (simp add: f_eq_dep_def eq_commute)

lemma f_eq_dep_trans:
  "f_eq_dep f g \<Longrightarrow> f_eq_dep g h \<Longrightarrow> f_eq_dep f h"
  by (auto simp: f_eq_dep_def)

lemma f_eq_dep_equiv:
  "(\<forall>f. f_eq_dep f f) \<and>
   (\<forall>f g. f_eq_dep f g \<longrightarrow> f_eq_dep g f) \<and>
   (\<forall>f g h. f_eq_dep f g \<longrightarrow> f_eq_dep g h \<longrightarrow> f_eq_dep f h)"
  by (auto simp: f_eq_dep_def)

context soft_dependent_family
begin
lemma f_eq_dep_valid:
  "dep_fun_wf f \<Longrightarrow> dep_fun_wf g \<Longrightarrow>
   (f_eq_dep f g \<longleftrightarrow> (\<forall>x. f x = g x))"
  by (simp add: f_eq_dep_def)
end

lemma f_eq_dep_encoding_iff:
  assumes encoding: "family_encoding S T encode decode"
    and f: "soft_dependent_family.dep_fun_wf S f"
    and g: "soft_dependent_family.dep_fun_wf S g"
  shows "f_eq_dep (\<lambda>i. encode i (f i)) (\<lambda>i. encode i (g i)) \<longleftrightarrow>
    f_eq_dep f g"
  using family_encoding_injective[OF encoding]
    f g unfolding f_eq_dep_def soft_dependent_family.dep_fun_wf_def by blast

definition f_eq :: "('a \<Rightarrow> 'b) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "f_eq f g \<longleftrightarrow> f_eq_dep f g"

lemma f_eq_iff_eq: "f_eq f g \<longleftrightarrow> f = g"
proof
  assume "f_eq f g"
  then show "f = g"
    by (auto simp: f_eq_def f_eq_dep_def intro: ext)
next
  assume "f = g"
  then show "f_eq f g"
    by (simp add: f_eq_def)
qed

lemma f_eq_refl [simp]: "f_eq f f"
  by (simp add: f_eq_def)

lemma f_eq_symm: "f_eq f g \<Longrightarrow> f_eq g f"
  by (simp add: f_eq_def f_eq_dep_def eq_commute)

lemma f_eq_trans: "f_eq f g \<Longrightarrow> f_eq g h \<Longrightarrow> f_eq f h"
  by (auto simp: f_eq_def f_eq_dep_def)

lemma f_eq_equiv:
  "(\<forall>f. f_eq f f) \<and>
   (\<forall>f g. f_eq f g \<longrightarrow> f_eq g f) \<and>
   (\<forall>f g h. f_eq f g \<longrightarrow> f_eq g h \<longrightarrow> f_eq f h)"
  by (auto simp: f_eq_def f_eq_dep_def)

definition f_eq2 :: "('a \<Rightarrow> 'b \<Rightarrow> 'c) \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> 'c) \<Rightarrow> bool" where
  "f_eq2 f g \<longleftrightarrow> (\<forall>x y. f x y = g x y)"

lemma f_eq2_refl [simp]: "f_eq2 f f"
  by (simp add: f_eq2_def)

lemma f_eq2_symm: "f_eq2 f g \<Longrightarrow> f_eq2 g f"
  by (simp add: f_eq2_def eq_commute)

lemma f_eq2_trans: "f_eq2 f g \<Longrightarrow> f_eq2 g h \<Longrightarrow> f_eq2 f h"
  by (auto simp: f_eq2_def)

lemma f_eq2_equiv:
  "(\<forall>f. f_eq2 f f) \<and>
   (\<forall>f g. f_eq2 f g \<longrightarrow> f_eq2 g f) \<and>
   (\<forall>f g h. f_eq2 f g \<longrightarrow> f_eq2 g h \<longrightarrow> f_eq2 f h)"
  by (auto simp: f_eq2_def)

end
