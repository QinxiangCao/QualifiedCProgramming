theory Coqlib_Test
  imports CompCert_Lib.Coqlib
begin

datatype ('a, 'b) inversion_tree =
    Inv_Leaf 'a
  | Inv_Node "('a, 'b) inversion_tree" 'b "('a, 'b) inversion_tree"

inductive inversion_only_zero :: "nat \<Rightarrow> bool" where
  zero: "inversion_only_zero 0"

inductive inversion_branch :: "nat \<Rightarrow> bool" where
  first: "inversion_branch 0"
| second: "inversion_branch 1"

lemma positive_constructor_values:
  "positive_nat xH = 1 \<and>
   positive_nat (xO xH) = 2 \<and>
   positive_nat (xI xH) = 3"
  by simp

lemma truncating_quotient_examples:
  "zquot 7 3 = 2 \<and> zquot (-7) 3 = -2 \<and>
   zquot 7 (-3) = -2 \<and> zquot (-7) (-3) = 2 \<and>
   zquot 7 0 = 0"
  by (simp add: zquot_def signed_divide_int_def)

lemma truncating_remainder_examples:
  "zrem 7 3 = 1 \<and> zrem (-7) 3 = -1 \<and>
   zrem 7 (-3) = 1 \<and> zrem (-7) (-3) = -1 \<and>
   zrem 7 0 = 7"
  by (simp add: zrem_def signed_modulo_int_def)

lemma truncating_quotient_source_formula:
  "zquot a b = (if b = 0 then 0 else sgn a * sgn b * (\<bar>a\<bar> div \<bar>b\<bar>))"
  by (cases "b = 0") (simp_all add: zquot_def signed_divide_int_def)

context
  fixes base :: 'a and f :: "positive \<Rightarrow> 'a \<Rightarrow> 'a"
begin

fun positive_rec_reference :: "nat \<Rightarrow> 'a" where
  "positive_rec_reference 0 = base"
| "positive_rec_reference (Suc n) = f (positive_of_index n) (positive_rec_reference n)"

lemma positive_rec_reference_equivalent:
  "positive_rec base f p = positive_rec_reference (positive_nat p - 1)"
proof -
  have reference_eq: "\<And>n. positive_rec base f (positive_of_index n) = positive_rec_reference n"
  proof -
    fix n
    show "positive_rec base f (positive_of_index n) = positive_rec_reference n"
      by (induction n) (simp_all add: positive_rec_base positive_rec_succ)
  qed
  show ?thesis using reference_eq[of "positive_nat p - 1"]
    unfolding positive_of_index_inverse .
qed

lemma positive_rec_successor_interface:
  "positive_rec base f xH = base"
  "positive_rec base f (positive_succ p) = f p (positive_rec base f p)"
  by (simp_all add: positive_rec_base positive_rec_succ)

end

lemma negative_power_is_zero: "zpow 3 (-1) = 0"
  by (simp add: zpow_def)

lemma inv_method:
  assumes H: "Some x = Some y"
  shows "x = y"
  by (Coqlib.inv H: H)

lemma inv_substitution_shape:
  assumes H: "Some x = Some y"
  shows "f x = f y"
  by (Coqlib.inv H: H)

lemma inv_custom_datatype:
  assumes H: "Inv_Leaf x = Inv_Leaf y"
  shows "f x = f y"
  by (Coqlib.inv H: H)

lemma inv_nested_datatype:
  assumes H:
    "Inv_Node (Inv_Leaf x) a (Inv_Leaf z) =
     Inv_Node (Inv_Leaf y) b (Inv_Leaf w)"
  shows "f x a z = f y b w"
  by (Coqlib.inv H: H)

lemma inv_distinct_constructors:
  assumes H: "Inv_Leaf x = Inv_Node l y r"
  shows P
  by (Coqlib.inv H: H)

lemma inv_inductive_predicate:
  assumes H: "inversion_only_zero (Suc n)"
  shows False
  by (Coqlib.inv H: H)

lemma inv_inductive_branch_order:
  assumes H: "inversion_branch n"
  shows "n = 0 \<or> n = 1"
  apply (Coqlib.inv H: H)
  apply (rule disjI1, assumption)
  apply (rule disjI2, assumption)
  done

lemma inv_conjunction_residual:
  assumes H: "P \<and> Q"
  shows P
  apply (Coqlib.inv H: H)
  apply assumption
  done

lemma inv_rejects_irrelevant_hypothesis:
  assumes H: P
  shows True
  by (fails \<open>Coqlib.inv H: H\<close>; simp)

lemma predSpec_method:
  assumes spec: "pred x y \<longleftrightarrow> P"
  shows "if pred x y then P else \<not> P"
  by (Coqlib.predSpec pred x y predspec: spec; simp_all)

lemma predSpec_false_branch:
  assumes spec: "pred x y \<longleftrightarrow> P" and np: "\<not> pred x y"
  shows "\<not> P"
  using np by (Coqlib.predSpec pred x y predspec: spec; simp_all)

lemma decEq_method: "f (x::int) = f x"
  by (Coqlib.decEq; simp)

lemma decEq_inequality_method:
  assumes "x \<noteq> y"
  shows "Some x \<noteq> Some y"
  by (Coqlib.decEq facts: assms)

lemma decEq_rejects_non_congruence:
  shows "even (2::nat)"
  by (fails \<open>Coqlib.decEq\<close>; simp)

lemma exploit_method:
  assumes implication: "P \<longrightarrow> Q" and P
  shows Q
  by (Coqlib.exploit rule_fact: implication; fact)

lemma exploit_instantiates_parameters:
  assumes rule: "\<And>x::int. P x \<longrightarrow> Q x" and px: "P 3"
  shows "Q 3"
  by (Coqlib.exploit rule_fact: rule; fact)

lemma exploit_rejects_unrelated_goal:
  assumes implication: "P \<longrightarrow> Q"
  shows True
  by (fails \<open>Coqlib.exploit rule_fact: implication\<close>; simp)

lemma extlia_method:
  assumes "x \<le> y" "y < z"
  shows "x < (z::int)"
  using assms by Coqlib.extlia

lemma extlia_unfolds_positive_order:
  assumes "Plt x y" "Ple y z"
  shows "Plt x z"
  using assms by Coqlib.extlia

lemma extlia_rejects_nonlinear_goal:
  shows "(x::int) * x \<ge> 0"
  by (fails \<open>Coqlib.extlia\<close>; simp)

end
