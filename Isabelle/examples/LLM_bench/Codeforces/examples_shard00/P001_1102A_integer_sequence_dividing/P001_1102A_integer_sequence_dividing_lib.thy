theory P001_1102A_integer_sequence_dividing_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" SpecHelpers
begin

unbundle sumlib_range_syntax
unbundle bit_operations_syntax

abbreviation (input) subset_sum where
  "subset_sum lo hi P f \<equiv> Finite_Operations.sum (finite_Z_range' lo hi P)
    (\<lambda>x. lo \<le> x \<and> x < hi \<and> P x) f"

definition DivisionDifference :: "int \<Rightarrow> (int \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> bool" where
  "DivisionDifference n chosen d \<longleftrightarrow>
    d = abs (subset_sum 1 (n+1) chosen (\<lambda>x. x) -
      subset_sum 1 (n+1) (\<lambda>x. \<not> chosen x) (\<lambda>x. x))"

definition Pre :: "int \<Rightarrow> bool" where
  "Pre n \<longleftrightarrow> 1 \<le> n \<and> n \<le> 2000000000"

definition Spec :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "Spec n out \<longleftrightarrow> MaxMin.min_value_of_subset (\<le>)
    (\<lambda>candidate. DivisionDifference n (fst candidate) (snd candidate)) snd out"

lemma land_one_mod__partition_parity:
  "(z::int) AND 1 = z mod 2"
  by (simp add: and_one_eq mod_2_eq_odd)

lemma subset_sum_as_indicator__partition_parity:
  "subset_sum low high P f = (ZSUM x = low ..< high. if P x then f x else 0)"
proof -
  have H: "foldr (\<lambda>x acc. f x + acc) (filter P xs) 0 =
    foldr (\<lambda>x acc. (if P x then f x else 0) + acc) xs 0" for xs
    by (induction xs) simp_all
  show ?thesis
    unfolding Finite_Operations.sum_def finite_Z_range'_def finite_Z_range_def prop_dec_def
    by (simp add: H)
qed

lemma range_sum_partition__partition_parity:
  "(ZSUM x = low ..< high. f x) =
    subset_sum low high P f + subset_sum low high (\<lambda>x. \<not> P x) f"
  unfolding subset_sum_as_indicator__partition_parity
  by (subst sum_Z_range_add[symmetric], rule sum_Z_range_ext) simp

lemma consecutive_sum_formula__partition_parity:
  assumes "0 \<le> n"
  shows "(ZSUM x = 1 ..< n+1. x) = n * (n+1) div 2"
proof -
  have H: "2 * (ZSUM x = 1 ..< int k+1. x) = int k * (int k+1)" for k
  proof (induction k)
    case 0 show ?case by (simp add: sum_Z_range_empty)
  next
    case (Suc k)
    have E: "int (Suc k)+1 = (int k+1)+1" by simp
    have R: "(ZSUM x = 1 ..< int (Suc k)+1. x) =
      (ZSUM x = 1 ..< int k+1. x) + (int k+1)"
      using sum_Z_range_extend_right[of 1 "int k+1" "\<lambda>x. x"] by simp
    show ?case unfolding R using Suc.IH by (simp add: algebra_simps)
  qed
  have D: "2 * (ZSUM x = 1 ..< n+1. x) = n*(n+1)"
    using H[of "nat n"] assms by simp
  show ?thesis using D by presburger
qed

lemma subset_sum_extend_exclude__partition_parity:
  assumes "1 \<le> high"
  shows "subset_sum 1 (high+1) (\<lambda>x. x < high \<and> P x) (\<lambda>x. x) =
    subset_sum 1 high P (\<lambda>x. x)"
  unfolding subset_sum_as_indicator__partition_parity
  using sum_Z_range_extend_right[OF assms, of "\<lambda>x. if x < high \<and> P x then x else 0"]
    sum_Z_range_ext[of 1 high "\<lambda>x. if x < high \<and> P x then x else 0"
      "\<lambda>x. if P x then x else 0"] by simp

lemma subset_sum_extend_include__partition_parity:
  assumes "1 \<le> high"
  shows "subset_sum 1 (high+1) (\<lambda>x. x = high \<or> (x < high \<and> P x)) (\<lambda>x. x) =
    subset_sum 1 high P (\<lambda>x. x) + high"
proof -
  have E: "(ZSUM x = 1 ..< high. if x = high \<or> (x < high \<and> P x) then x else 0) =
    (ZSUM x = 1 ..< high. if P x then x else 0)"
    by (rule sum_Z_range_ext) auto
  show ?thesis unfolding subset_sum_as_indicator__partition_parity
    using sum_Z_range_extend_right[OF assms, of
      "\<lambda>x. if x = high \<or> (x < high \<and> P x) then x else 0"] E by simp
qed

lemma consecutive_subset_sum_representable__partition_parity:
  assumes "0 \<le> s \<and> s \<le> (ZSUM x = 1 ..< int k+1. x)"
  shows "\<exists>P. subset_sum 1 (int k+1) P (\<lambda>x. x) = s"
  using assms
proof (induction k arbitrary: s)
  case 0
  then have "s = 0" by (simp add: sum_Z_range_empty)
  then show ?case by (intro exI[of _ "\<lambda>_. False"])
    (simp add: Finite_Operations.sum_def finite_Z_range'_def prop_dec_def Zrange_def)
next
  case (Suc k)
  let ?h = "int k+1"
  let ?t = "ZSUM x = 1 ..< ?h. x"
  have T: "?h - 1 \<le> ?t"
    using sum_Z_range_lower_bound[of 1 ?h 1 "\<lambda>x. x"] by simp
  have E: "(ZSUM x = 1 ..< int (Suc k)+1. x) = ?t+?h"
    using sum_Z_range_extend_right[of 1 ?h "\<lambda>x. x"] by simp
  show ?case
  proof (cases "s < ?h")
    case True
    have B: "0 \<le> s \<and> s \<le> ?t" using Suc.prems T True by linarith
    obtain P where P: "subset_sum 1 ?h P (\<lambda>x. x) = s"
      using Suc.IH[OF B] by blast
    have "subset_sum 1 (int (Suc k)+1) (\<lambda>x. x < ?h \<and> P x) (\<lambda>x. x) = s"
      using subset_sum_extend_exclude__partition_parity[of ?h P] P by simp
    then show ?thesis by blast
  next
    case False
    have B: "0 \<le> s-?h \<and> s-?h \<le> ?t" using Suc.prems E False by linarith
    obtain P where P: "subset_sum 1 ?h P (\<lambda>x. x) = s-?h"
      using Suc.IH[OF B] by blast
    have "subset_sum 1 (int (Suc k)+1) (\<lambda>x. x = ?h \<or> (x < ?h \<and> P x)) (\<lambda>x. x) = s"
      using subset_sum_extend_include__partition_parity[of ?h P] P by simp
    then show ?thesis by blast
  qed
qed

lemma balanced_consecutive_partition__partition_parity:
  assumes "1 \<le> n"
  shows "\<exists>chosen. DivisionDifference n chosen ((n*(n+1) div 2) AND 1)"
proof -
  let ?t = "n*(n+1) div 2"
  have T: "(ZSUM x = 1 ..< n+1. x) = ?t"
    by (rule consecutive_sum_formula__partition_parity) (use assms in linarith)
  have NN: "0 \<le> n*(n+1)" using assms by (intro mult_nonneg_nonneg) linarith+
  have N: "0 \<le> ?t" using NN by simp
  have HB: "0 \<le> ?t div 2 \<and> ?t div 2 \<le> ?t" using N by presburger
  have H: "0 \<le> ?t div 2 \<and> ?t div 2 \<le> (ZSUM x = 1 ..< int (nat n)+1. x)"
    using HB T assms by simp
  have EX: "\<exists>chosen. subset_sum 1 (n+1) chosen (\<lambda>x. x) = ?t div 2"
    using consecutive_subset_sum_representable__partition_parity[OF H] assms by simp
  obtain chosen where L: "subset_sum 1 (n+1) chosen (\<lambda>x. x) = ?t div 2"
    using EX by blast
  have R: "?t = subset_sum 1 (n+1) chosen (\<lambda>x. x) +
    subset_sum 1 (n+1) (\<lambda>x. \<not> chosen x) (\<lambda>x. x)"
    using range_sum_partition__partition_parity[of 1 "n+1" "\<lambda>x. x" chosen] T by simp
  have M: "0 \<le> ?t mod 2" "?t mod 2 < 2" by simp_all
  have D: "?t = ?t div 2 * 2 + ?t mod 2" by presburger
  have "DivisionDifference n chosen (?t AND 1)"
    unfolding DivisionDifference_def land_one_mod__partition_parity using L R M D by linarith
  then show ?thesis by blast
qed

lemma partition_difference_parity_lower_bound__partition_parity:
  assumes "0 \<le> n" "DivisionDifference n chosen d"
  shows "(n*(n+1) div 2) AND 1 \<le> d"
proof -
  let ?a = "subset_sum 1 (n+1) chosen (\<lambda>x. x)"
  let ?b = "subset_sum 1 (n+1) (\<lambda>x. \<not> chosen x) (\<lambda>x. x)"
  let ?t = "n*(n+1) div 2"
  have T: "?t = ?a+?b"
    using consecutive_sum_formula__partition_parity[OF assms(1)]
      range_sum_partition__partition_parity[of 1 "n+1" "\<lambda>x. x" chosen] by simp
  have D: "d = abs (?a-?b)" using assms(2) by (simp add: DivisionDifference_def)
  have M: "?t mod 2 < 2" by simp
  have "?t mod 2 \<le> abs (?a-?b)"
  proof (cases "?a = ?b")
    case True
    have "?t mod 2 = 0" using T True by presburger
    then show ?thesis by simp
  next
    case False
    have "0 < abs (?a-?b)" using False by simp
    then show ?thesis using M by linarith
  qed
  then show ?thesis by (simp add: land_one_mod__partition_parity D)
qed

lemma spec_parity_optimal__partition_parity:
  assumes "1 \<le> n"
  shows "Spec n ((n*(n+1) div 2) AND 1)"
proof -
  obtain chosen where L: "DivisionDifference n chosen ((n*(n+1) div 2) AND 1)"
    using balanced_consecutive_partition__partition_parity[OF assms] by blast
  show ?thesis unfolding Spec_def MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def
    by (intro exI[of _ "(chosen, (n*(n+1) div 2) AND 1)"] conjI allI impI)
      (use L partition_difference_parity_lower_bound__partition_parity assms in auto)
qed

end
