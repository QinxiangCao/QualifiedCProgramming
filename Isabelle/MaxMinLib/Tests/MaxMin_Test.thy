theory MaxMin_Test
  imports "MaxMinLib.MaxMin_Interface"
begin

definition left_tie :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "left_tie = (\<le>)"

definition right_tie :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "right_tie = (<)"

definition reverse_order :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "reverse_order = (\<ge>)"

interpretation L: TotalOrder "((\<le>) :: int \<Rightarrow> int \<Rightarrow> bool)"
  by unfold_locales auto

interpretation Rev: TotalOrder reverse_order
  unfolding reverse_order_def by unfold_locales auto

lemma dictionaries_are_values:
  "left_tie \<noteq> right_tie \<and> left_tie 0 0 \<and> \<not> right_tie 0 0"
  unfolding left_tie_def right_tie_def
  by (auto dest: fun_cong[where x=0])

lemma source_constructor_certificate:
  "TotalOrder ((\<le>) :: int \<Rightarrow> int \<Rightarrow> bool)"
  by (rule TotalOrder.intro) auto

lemma decision_selection_is_first_class:
  "(if choose_left then left_tie else right_tie) 0 0 = choose_left"
  unfolding left_tie_def right_tie_def by simp

lemma computational_dictionary_passing:
  "MaxMin.le_max left_tie (-2) 3 = 3"
  "MaxMin.le_max right_tie (-2) 3 = 3"
  "MaxMin.le_max reverse_order (-2) 3 = -2"
  "MaxMin.le_min reverse_order (-2) 3 = 3"
  unfolding MaxMin.le_max_def MaxMin.le_min_def ord.max_def ord.min_def
    left_tie_def right_tie_def reverse_order_def by simp_all

lemma equality_branch_not_relation:
  "\<not> right_tie 2 2 \<and> (2::int) \<le> 2"
  unfolding right_tie_def by simp

lemma invalid_relation_has_no_laws:
  "\<not> TotalOrder ((<) :: int \<Rightarrow> int \<Rightarrow> bool)"
proof
  assume A: "TotalOrder ((<) :: int \<Rightarrow> int \<Rightarrow> bool)"
  interpret A: TotalOrder "((<) :: int \<Rightarrow> int \<Rightarrow> bool)"
    by (rule A)
  show False using A.le_refl[of 0] by simp
qed

context
  fixes le decision :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes order: "TotalOrder le"
    and valid: "\<And>x y. if decision x y then le x y else le y x"
begin

interpretation O: TotalOrder le by fact

lemma decision_max_result:
  "(if decision x y then y else x) = MaxMin.le_max le x y"
  using valid[of x y] unfolding MaxMin.le_max_def ord.max_def
  by (auto intro: O.le_antisym)

lemma decision_min_result:
  "(if decision x y then x else y) = MaxMin.le_min le x y"
  using valid[of x y] unfolding MaxMin.le_min_def ord.min_def
  by (auto intro: O.le_antisym)

end

lemma source_certificate_implies_order:
  assumes refl: "\<And>x. le x x"
    and trans: "\<And>x y z. le x y \<Longrightarrow> le y z \<Longrightarrow> le x z"
    and antisym: "\<And>x y. le x y \<Longrightarrow> le y x \<Longrightarrow> x = y"
    and decision: "\<And>x y. if d x y then le x y else le y x"
  shows "TotalOrder le"
proof -
  have total: "\<And>x y. le x y \<or> le y x"
    using decision by metis
  show ?thesis
    by unfold_locales (rule refl, rule trans, assumption, assumption,
      rule antisym, assumption, assumption, rule total)
qed

lemma order_has_source_decision:
  assumes order: "TotalOrder le"
  shows "if le x y then le x y else le y x"
  using TotalOrder.le_total[OF order, of x y] by auto

lemma standard_max_source_equation:
  "MaxMin.le_max le x y \<equiv> (if le x y then y else x)"
  unfolding MaxMin.le_max_def ord.max_def by (rule reflexive)

lemma standard_min_source_equation:
  "MaxMin.le_min le x y \<equiv> (if le x y then x else y)"
  unfolding MaxMin.le_min_def ord.min_def by (rule reflexive)

context
  fixes r s :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes R: "TotalOrder r" and S: "TotalOrder s"
begin

interpretation A: TotalOrder r by fact
interpretation B: TotalOrder s by fact

lemma independent_standard_instances:
  "MaxMin.le_max r x y = MaxMin.le_max r y x"
  "MaxMin.le_min s x y = MaxMin.le_min s y x"
  unfolding MaxMin.le_max_def MaxMin.le_min_def
  by (rule A.standard.max.commute, rule B.standard.min.commute)

end

lemma empty_and_default:
  "\<not> MaxMin.max_value_of_subset (\<le>) (\<lambda>(_::bool). False) (\<lambda>_. 0::int) n"
  "MaxMin.max_value_of_subset_with_default (\<le>) (\<lambda>(_::bool). False)
      (\<lambda>_. 0::int) d n \<longleftrightarrow> d = n"
  "MaxMin.min_value_of_subset_with_default (\<le>) (\<lambda>(_::bool). False)
      (\<lambda>_. 0::int) d n \<longleftrightarrow> n = d"
  unfolding MaxMin.max_value_of_subset_def
    MaxMin.max_object_of_subset_def
    MaxMin.max_value_of_subset_with_default_def
    MaxMin.min_value_of_subset_with_default_def
    MaxMin.min_value_of_subset_def
    MaxMin.min_object_of_subset_def by simp_all

lemma different_objects_same_maximum:
  "MaxMin.max_object_of_subset (\<le>) (\<lambda>(_::bool). True) (\<lambda>_. (7::int)) True"
  "MaxMin.max_object_of_subset (\<le>) (\<lambda>(_::bool). True) (\<lambda>_. (7::int)) False"
  unfolding MaxMin.max_object_of_subset_def by simp_all

lemma not_every_predicate_has_a_maximum:
  "\<not> (\<exists>n. MaxMin.max_value_of_subset (\<le>) (\<lambda>(_::nat). True) id n)"
proof
  assume "\<exists>n. MaxMin.max_value_of_subset (\<le>) (\<lambda>(_::nat). True) id n"
  then obtain n where "\<forall>b::nat. b \<le> n"
    unfolding MaxMin.max_value_of_subset_def
      MaxMin.max_object_of_subset_def by auto
  then have "Suc n \<le> n" by blast
  then show False by simp
qed

lemma concrete_totality_cases:
  "(x::int) \<le> y \<or> y \<le> x"
  "(a::nat) \<le> b \<or> b \<le> a"
  "Nat_op_le n m \<or> Nat_op_le m n"
  "Z_op_le p q \<or> Z_op_le q p"
  by (rule Z_le_total, rule Nat_le_total, rule Nat_op_le_total, rule Z_op_le_total)

lemma branch_certificate_implies_totality:
  assumes "if decision then P else Q"
  shows "P \<or> Q"
  using assms by (cases decision) auto

lemma options_are_positive_infinity:
  "Z_op_le (Some (-3)) None"
  "\<not> Z_op_le None (Some 2)"
  "Nat_op_plus (Some 2) None = None"
  "Z_op_plus None (Some (-3)) = None"
  "Z_op_min (Some (-3)) None = Some (-3)"
  "Nat_op_min None (Some 0) = Some 0"
  unfolding Z_op_le_def Nat_op_plus_def Z_op_plus_def Z_op_min_def Nat_op_min_def
  by simp_all

lemma finite_list_minimum:
  "\<exists>a. MaxMin.min_object_of_subset Z_op_le
    (\<lambda>x. x \<in> set [Some (-1), None, Some 2, Some (-1)]) id a"
  by (rule Z_op_finite_min[where x="Some (-1)" and xs="[Some (-1), None, Some 2, Some (-1)]"])
    auto



end
