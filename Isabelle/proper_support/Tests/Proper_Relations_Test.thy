theory Proper_Relations_Test
  imports Proper_Support.Proper_Relations
begin

lemma positive: "Proper (respectful (\<le>) (\<le>)) (\<lambda>x::int. x + 1)"
  unfolding Proper_def respectful_def by simp

lemma application: "(x::int) \<le> y \<Longrightarrow> x + 1 \<le> y + 1"
  by (rule positive[proper_rule])

lemma contravariant:
  "Proper (respectful (conversep ((\<le>) :: int \<Rightarrow> int \<Rightarrow> bool)) (\<le>)) uminus"
  unfolding Proper_def respectful_def conversep_iff by simp

lemma direction_matters:
  "\<not> Proper (respectful ((\<le>) :: int \<Rightarrow> int \<Rightarrow> bool) (\<le>)) uminus"
  unfolding Proper_def respectful_def
  by (intro notI, drule spec[where x=0], drule spec[where x=1], simp)

lemma heterogeneous:
  "respectful (\<lambda>(x::nat) (y::int). int x = y) (=) int id"
  unfolding respectful_def by simp

lemma two_arguments:
  "Proper (respectful ((=) :: nat \<Rightarrow> nat \<Rightarrow> bool)
     (respectful ((=) :: bool \<Rightarrow> bool \<Rightarrow> bool) (=))) Pair"
  unfolding Proper_def respectful_def by simp

lemma implication_result:
  "Proper (respectful ((\<le>) :: int \<Rightarrow> int \<Rightarrow> bool)
      (\<lambda>p q. p \<longrightarrow> q)) (\<lambda>x. 0 \<le> x)"
  unfolding Proper_def respectful_def by auto

lemma implication_is_not_equivalence:
  "\<not> Proper (respectful ((\<le>) :: int \<Rightarrow> int \<Rightarrow> bool)
      (\<lambda>p q. p \<longleftrightarrow> q)) (\<lambda>x. 0 \<le> x)"
  unfolding Proper_def respectful_def
  by (intro notI, drule spec[where x="-1"], drule spec[where x=0], simp)

lemma binary_application:
  assumes p: "Proper (respectful R (respectful S T)) f"
    and r: "R x x'" and s: "S y y'"
  shows "T (f x y) (f x' y')"
  by (rule p[proper_rule, OF r s])

lemma implication_premise_is_preserved:
  assumes p: "Proper (respectful (\<longrightarrow>) R) f"
    and h: "P \<longrightarrow> Q"
  shows "R (f P) (f Q)"
  by (rule p[proper_rule, OF h])

lemma higher_order_contract:
  "Proper (respectful R S) f \<Longrightarrow> Proper (respectful R S) f"
  by assumption

lemma higher_order_application:
  assumes mono: "\<And>x y. R x y \<Longrightarrow> S (f x) (f y)"
    and xy: "R x y"
  shows "S (f x) (f y)"
  by (rule higher_order_contract[where R=R and S=S and f=f, proper_rule_full, OF mono xy])

ML \<open>
val _ = List.app (fn th => if Thm.nprems_of th = 0 then ()
  else error "Operation definition acquired a law premise") @{thms Proper_def respectful_def};
\<close>

ML \<open>
val _ = if null (Thm_Deps.all_oracles @{thms positive application contravariant
  direction_matters heterogeneous two_arguments respectful_rel_fun implication_result
  implication_is_not_equivalence binary_application}) then ()
  else error "Unexpected Proper support oracle";
\<close>

end
