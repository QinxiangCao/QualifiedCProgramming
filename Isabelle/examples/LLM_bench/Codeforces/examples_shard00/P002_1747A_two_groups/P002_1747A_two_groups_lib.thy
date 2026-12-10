theory P002_1747A_two_groups_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "SumLib.ZRange" "MaxMinLib.MaxMin"
begin

definition TwoGroupValue :: "int list \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> bool" where
  "TwoGroupValue a first v \<longleftrightarrow>
    v =
      abs (Finite_Operations.sum (finite_Z_range' 0 (Zlength a) first)
        (\<lambda>i. 0 \<le> i \<and> i < Zlength a \<and> first i) (\<lambda>i. Znth i a 0)) -
      abs (Finite_Operations.sum (finite_Z_range' 0 (Zlength a) (\<lambda>i. \<not> first i))
        (\<lambda>i. 0 \<le> i \<and> i < Zlength a \<and> \<not> first i) (\<lambda>i. Znth i a 0))"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre a \<longleftrightarrow> 1 \<le> Zlength a \<and> Zlength a \<le> 100000 \<and>
    list_all (\<lambda>x. -1000000000 \<le> x \<and> x \<le> 1000000000) a"

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec a out \<longleftrightarrow> MaxMin.max_value_of_subset (\<le>)
    (\<lambda>candidate. TwoGroupValue a (fst candidate) (snd candidate)) snd out"

lemma partition_indexed_sum__final_result:
  "Finite_Operations.sum (finite_Z_range' low high first)
      (\<lambda>i. low \<le> i \<and> i < high \<and> first i) f +
    Finite_Operations.sum (finite_Z_range' low high (\<lambda>i. \<not> first i))
      (\<lambda>i. low \<le> i \<and> i < high \<and> \<not> first i) f =
    Finite_Operations.sum (finite_Z_range low high) (\<lambda>i. low \<le> i \<and> i < high) f"
  for low high :: int and first :: "int \<Rightarrow> bool" and f :: "int \<Rightarrow> int"
proof -
  note finite_Z_range_valid[where low=low and high=high]
    finite_Z_range'_valid[where low=low and high=high and P=first]
    finite_Z_range'_valid[where low=low and high=high and P="\<lambda>i. \<not> first i"]
  have H: "foldr (\<lambda>x acc. f x + acc) (filter first xs) 0 +
      foldr (\<lambda>x acc. f x + acc) (filter (\<lambda>x. \<not> first x) xs) 0 =
      foldr (\<lambda>x acc. f x + acc) xs 0" for xs
    by (induction xs) (auto simp: algebra_simps)
  show ?thesis
    by (simp add: Finite_Operations.sum_def finite_Z_range'_def finite_Z_range_def prop_dec_def H)
qed

lemma indexed_sum_all__final_result:
  "Finite_Operations.sum (finite_Z_range' low high (\<lambda>_. True))
      (\<lambda>i. low \<le> i \<and> i < high \<and> True) f =
    Finite_Operations.sum (finite_Z_range low high) (\<lambda>i. low \<le> i \<and> i < high) f"
  for low high :: int and f :: "int \<Rightarrow> int"
  by (simp add: Finite_Operations.sum_def finite_Z_range'_def finite_Z_range_def prop_dec_def)

lemma indexed_sum_none__final_result:
  "Finite_Operations.sum (finite_Z_range' low high (\<lambda>_. \<not> True))
      (\<lambda>i. low \<le> i \<and> i < high \<and> \<not> True) f = 0"
  for low high :: int and f :: "int \<Rightarrow> int"
  by (simp add: Finite_Operations.sum_def finite_Z_range'_def prop_dec_def)

lemma two_group_value_upper_bound__final_result:
  "TwoGroupValue a first v \<Longrightarrow> v \<le> abs (ListLib.sum a)"
proof -
  assume V: "TwoGroupValue a first v"
  let ?x = "Finite_Operations.sum (finite_Z_range' 0 (Zlength a) first)
    (\<lambda>i. 0 \<le> i \<and> i < Zlength a \<and> first i) (\<lambda>i. Znth i a 0)"
  let ?y = "Finite_Operations.sum (finite_Z_range' 0 (Zlength a) (\<lambda>i. \<not> first i))
    (\<lambda>i. 0 \<le> i \<and> i < Zlength a \<and> \<not> first i) (\<lambda>i. Znth i a 0)"
  have P: "?x + ?y = ListLib.sum a"
    by (simp only: partition_indexed_sum__final_result list_sum_as_Z_range_sum)
  have T: "abs (?x + ?y + -?y) \<le> abs (?x + ?y) + abs (-?y)"
    by (rule abs_triangle_ineq)
  show ?thesis using V T P unfolding TwoGroupValue_def by (simp add: algebra_simps; linarith)
qed

lemma spec_abs_total__final_result:
  "Spec a (abs (ListLib.sum a))"
proof -
  have V: "TwoGroupValue a (\<lambda>_. True) (abs (ListLib.sum a))"
    unfolding TwoGroupValue_def
    by (simp only: indexed_sum_all__final_result indexed_sum_none__final_result
      list_sum_as_Z_range_sum abs_zero diff_zero)
  show ?thesis
    unfolding Spec_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
    apply (rule exI[where x="((\<lambda>_::int. True), abs (ListLib.sum a))"])
    using V two_group_value_upper_bound__final_result by auto
qed

end
