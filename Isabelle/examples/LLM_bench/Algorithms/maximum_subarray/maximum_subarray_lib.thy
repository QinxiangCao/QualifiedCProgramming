theory maximum_subarray_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "MaxMinLib.MaxMin_Interface"
begin

definition max_Z :: "int \<Rightarrow> int \<Rightarrow> int" where
  "max_Z a b = max a b"

definition SubarraySum :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "SubarraySum l lo hi s \<longleftrightarrow>
    0 \<le> lo \<and> lo < hi \<and> hi \<le> Zlength l \<and> s = ListLib.sum (sublist lo hi l)"

definition MaxSuffixSumPrefix :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MaxSuffixSumPrefix l i ans \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>) (\<lambda>lo. 0 \<le> lo \<and> lo < i)
      (\<lambda>lo. ListLib.sum (sublist lo i l)) ans"

definition MaxSubarraySumPrefix :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MaxSubarraySumPrefix l i ans \<longleftrightarrow>
    MaxMin.max_value_of_subset (\<le>)
      (\<lambda>(lo, hi). 0 \<le> lo \<and> lo < hi \<and> hi \<le> i)
      (\<lambda>(lo, hi). ListLib.sum (sublist lo hi l)) ans"

lemma sum_sublist_single:
  fixes l :: "int list" and n :: int
  assumes "0 \<le> n \<and> n < Zlength l"
  shows "ListLib.sum (sublist n (n + 1) l) = Znth n l 0"
  using assms sublist_single[of n l 0] by (simp add: ListLib.sum_def)

lemma sum_sublist_snoc:
  fixes l :: "int list" and lo hi :: int
  assumes "0 \<le> lo \<and> lo \<le> hi" "hi + 1 \<le> Zlength l"
  shows "ListLib.sum (sublist lo (hi + 1) l) =
    ListLib.sum (sublist lo hi l) + Znth hi l 0"
proof -
  have split: "sublist lo (hi + 1) l = sublist lo hi l @ sublist hi (hi + 1) l"
    using assms by (intro sublist_split; linarith)
  show ?thesis using assms by (simp add: split sum_sublist_single)
qed

lemma MaxSuffixSumPrefix_single:
  fixes l :: "int list"
  assumes "1 \<le> Zlength l"
  shows "MaxSuffixSumPrefix l 1 (Znth 0 l 0)"
proof -
  have single: "\<And>lo :: int. 0 \<le> lo \<Longrightarrow> lo < 1 \<Longrightarrow> lo = 0" by linarith
  have h: "0 \<le> (0::int) \<and> 0 < Zlength l" using assms by linarith
  have eq: "ListLib.sum (sublist 0 1 l) = Znth 0 l 0"
    using sum_sublist_single[OF h] by simp
  show ?thesis
    unfolding MaxSuffixSumPrefix_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
    using eq by (intro exI[of _ 0]; auto dest: single)
qed

lemma MaxSubarraySumPrefix_single:
  fixes l :: "int list"
  assumes "1 \<le> Zlength l"
  shows "MaxSubarraySumPrefix l 1 (Znth 0 l 0)"
proof -
  have single: "\<And>lo hi :: int. 0 \<le> lo \<Longrightarrow> lo < hi \<Longrightarrow> hi \<le> 1 \<Longrightarrow> lo = 0 \<and> hi = 1"
    by linarith
  have h: "0 \<le> (0::int) \<and> 0 < Zlength l" using assms by linarith
  have eq: "ListLib.sum (sublist 0 1 l) = Znth 0 l 0"
    using sum_sublist_single[OF h] by simp
  show ?thesis
    unfolding MaxSubarraySumPrefix_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
    using eq by (intro exI[of _ "(0, 1)"]; auto dest: single)
qed

lemma MaxSuffixSumPrefix_step:
  fixes l :: "int list" and i cur :: int
  assumes "0 \<le> i" "i + 1 \<le> Zlength l" "MaxSuffixSumPrefix l i cur"
  shows "MaxSuffixSumPrefix l (i + 1) (max_Z (Znth i l 0) (cur + Znth i l 0))"
proof -
  obtain a where a: "0 \<le> a" "a < i" "ListLib.sum (sublist a i l) = cur"
    "\<And>b. 0 \<le> b \<Longrightarrow> b < i \<Longrightarrow> ListLib.sum (sublist b i l) \<le> cur"
    using assms(3) unfolding MaxSuffixSumPrefix_def MaxMin.max_value_of_subset_def
      MaxMin.max_object_of_subset_def by blast
  have extend: "\<And>b. 0 \<le> b \<Longrightarrow> b < i \<Longrightarrow>
    ListLib.sum (sublist b (i + 1) l) = ListLib.sum (sublist b i l) + Znth i l 0"
    using assms by (intro sum_sublist_snoc; linarith)
  have singleton: "ListLib.sum (sublist i (i + 1) l) = Znth i l 0"
    using assms by (intro sum_sublist_single; linarith)
  show ?thesis
  proof (cases "Znth i l 0 \<le> cur + Znth i l 0")
    case True
    have bound: "\<And>b. 0 \<le> b \<and> b < i + 1 \<Longrightarrow>
      ListLib.sum (sublist b (i + 1) l) \<le> cur + Znth i l 0"
    proof -
      fix b assume b: "0 \<le> b \<and> b < i + 1"
      show "ListLib.sum (sublist b (i + 1) l) \<le> cur + Znth i l 0"
      proof (cases "b = i")
        case True then show ?thesis using singleton \<open>Znth i l 0 \<le> cur + Znth i l 0\<close> by simp
      next
        case False
        have "b < i" using b False by linarith
        then show ?thesis using a(4)[of b] extend[of b] b by linarith
      qed
    qed
    show ?thesis
      unfolding MaxSuffixSumPrefix_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def max_Z_def
      using a extend[of a] bound True by (intro exI[of _ a]; auto)
  next
    case False
    have bound: "\<And>b. 0 \<le> b \<and> b < i + 1 \<Longrightarrow>
      ListLib.sum (sublist b (i + 1) l) \<le> Znth i l 0"
    proof -
      fix b assume b: "0 \<le> b \<and> b < i + 1"
      show "ListLib.sum (sublist b (i + 1) l) \<le> Znth i l 0"
      proof (cases "b = i")
        case True then show ?thesis using singleton by simp
      next
        case False
        have "b < i" using b False by linarith
        then show ?thesis using a(4)[of b] extend[of b] b \<open>\<not> Znth i l 0 \<le> cur + Znth i l 0\<close> by linarith
      qed
    qed
    show ?thesis
      unfolding MaxSuffixSumPrefix_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def max_Z_def
      using assms(1) singleton bound False by (intro exI[of _ i]; auto)
  qed
qed

lemma MaxSubarraySumPrefix_step:
  fixes l :: "int list" and i res cur :: int
  assumes "MaxSubarraySumPrefix l i res" "MaxSuffixSumPrefix l (i + 1) cur"
  shows "MaxSubarraySumPrefix l (i + 1) (max_Z res cur)"
proof -
  obtain lo hi where old: "0 \<le> lo" "lo < hi" "hi \<le> i"
    "ListLib.sum (sublist lo hi l) = res"
    "\<And>a b. 0 \<le> a \<Longrightarrow> a < b \<Longrightarrow> b \<le> i \<Longrightarrow> ListLib.sum (sublist a b l) \<le> res"
    using assms(1) unfolding MaxSubarraySumPrefix_def MaxMin.max_value_of_subset_def
      MaxMin.max_object_of_subset_def by auto
  obtain s where suffix: "0 \<le> s" "s < i + 1" "ListLib.sum (sublist s (i + 1) l) = cur"
    "\<And>a. 0 \<le> a \<Longrightarrow> a < i + 1 \<Longrightarrow> ListLib.sum (sublist a (i + 1) l) \<le> cur"
    using assms(2) unfolding MaxSuffixSumPrefix_def MaxMin.max_value_of_subset_def
      MaxMin.max_object_of_subset_def by blast
  have bound: "\<And>a b. 0 \<le> a \<and> a < b \<and> b \<le> i + 1 \<Longrightarrow>
    ListLib.sum (sublist a b l) \<le> max res cur"
  proof -
    fix a b assume h: "0 \<le> a \<and> a < b \<and> b \<le> i + 1"
    show "ListLib.sum (sublist a b l) \<le> max res cur"
    proof (cases "b = i + 1")
      case True
      have at: "ListLib.sum (sublist a (i + 1) l) \<le> cur"
        using suffix(4)[of a] h True by auto
      show ?thesis using at True by (auto simp: max_def)
    next
      case False
      have "b \<le> i" using h False by linarith
      then have at: "ListLib.sum (sublist a b l) \<le> res"
        using old(5)[of a b] h by blast
      show ?thesis using at by (auto simp: max_def)
    qed
  qed
  show ?thesis
  proof (cases "cur \<le> res")
    case True
    show ?thesis
      unfolding MaxSubarraySumPrefix_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def max_Z_def
      using old bound True by (intro exI[of _ "(lo, hi)"]; auto)
  next
    case False
    show ?thesis
      unfolding MaxSubarraySumPrefix_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def max_Z_def
      using suffix bound False by (intro exI[of _ "(s, i + 1)"]; auto)
  qed
qed

lemma sum_upper_bound:
  fixes l :: "int list" and b :: int
  assumes "0 \<le> b" "\<forall>i. 0 \<le> i \<and> i < Zlength l \<longrightarrow> Znth i l 0 \<le> b"
  shows "ListLib.sum l \<le> Zlength l * b"
  using assms
proof (induction l)
  case Nil then show ?case by (simp add: ListLib.sum_def)
next
  case (Cons a l)
  have head: "a \<le> b" using Cons.prems(2)[rule_format, of 0] by (simp add: Znth_def)
  have tail: "\<forall>i. 0 \<le> i \<and> i < Zlength l \<longrightarrow> Znth i l 0 \<le> b"
  proof (intro allI impI)
    fix i assume h: "0 \<le> i \<and> i < Zlength l"
    have at: "Znth (i + 1) (a # l) 0 \<le> b" using Cons.prems(2) h by simp
    show "Znth i l 0 \<le> b" using at h by (simp add: Znth_cons)
  qed
  show ?case using Cons.IH[OF Cons.prems(1) tail] head
    by (simp add: ListLib.sum_def algebra_simps)
qed

lemma sum_sublist_upper_bound:
  fixes l :: "int list" and lo hi n b :: int
  assumes "0 \<le> b" "0 \<le> lo \<and> lo \<le> hi" "hi \<le> n" "n \<le> Zlength l"
    "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> Znth k l 0 \<le> b"
  shows "ListLib.sum (sublist lo hi l) \<le> (hi - lo) * b"
proof -
  have len: "Zlength (sublist lo hi l) = hi - lo" using assms by (intro Zlength_sublist; linarith)
  have bound: "\<forall>j. 0 \<le> j \<and> j < Zlength (sublist lo hi l) \<longrightarrow> Znth j (sublist lo hi l) 0 \<le> b"
  proof (intro allI impI)
    fix j assume h: "0 \<le> j \<and> j < Zlength (sublist lo hi l)"
    have idx: "0 \<le> j + lo \<and> j + lo < n" using h assms len by linarith
    have eq: "Znth j (sublist lo hi l) 0 = Znth (j + lo) l 0"
      using assms h len by (intro Znth_sublist; linarith)
    show "Znth j (sublist lo hi l) 0 \<le> b" using assms(5) idx eq by simp
  qed
  show ?thesis using sum_upper_bound[OF assms(1) bound] len by simp
qed

lemma MaxSuffixSumPrefix_upper_bound:
  fixes l :: "int list" and i ans n :: int
  assumes "0 \<le> i \<and> i \<le> n" "n \<le> Zlength l" "n \<le> 100000"
    "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> Znth k l 0 \<le> 10000"
    "MaxSuffixSumPrefix l i ans"
  shows "ans \<le> 1000000000"
proof -
  obtain lo where lo: "0 \<le> lo" "lo < i" "ListLib.sum (sublist lo i l) = ans"
    using assms(5) unfolding MaxSuffixSumPrefix_def MaxMin.max_value_of_subset_def
      MaxMin.max_object_of_subset_def by blast
  have "ans \<le> (i - lo) * 10000"
    using sum_sublist_upper_bound[of 10000 lo i n l] assms lo by simp
  moreover have "i - lo \<le> 100000" using assms(1,3) lo(1) by linarith
  then have "(i - lo) * 10000 \<le> (100000::int) * 10000"
    by (rule mult_right_mono) simp
  ultimately show ?thesis by simp
qed

end
