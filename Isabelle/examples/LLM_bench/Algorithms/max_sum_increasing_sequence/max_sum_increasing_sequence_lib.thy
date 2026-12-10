theory max_sum_increasing_sequence_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
    "AUXLib.MonotonicList" "AUXLib.ListLib" "MaxMinLib.MaxMin_Interface"
begin

definition MSISStrictlyIncreasingValues :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "MSISStrictlyIncreasingValues l idxs \<longleftrightarrow>
    (\<forall>p q. 0 \<le> p \<and> p < q \<and> q < Zlength idxs \<longrightarrow>
      Znth (Znth p idxs 0) l 0 < Znth (Znth q idxs 0) l 0)"

definition MSISValidSubsequence :: "int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "MSISValidSubsequence l limit idxs \<longleftrightarrow>
    (0 \<le> limit \<and> limit \<le> Zlength l) \<and> 0 < Zlength idxs \<and>
    list_all (\<lambda>idx. 0 \<le> idx \<and> idx < limit) idxs \<and>
    mono_inc idxs \<and> MSISStrictlyIncreasingValues l idxs"

definition MSISSubsequenceSum :: "int list \<Rightarrow> int list \<Rightarrow> int" where
  "MSISSubsequenceSum l idxs = ListLib.sum (map (\<lambda>idx. Znth idx l 0) idxs)"

definition MSISPrefix :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MSISPrefix l limit ans \<longleftrightarrow>
    max_value_of_subset (\<le>) (MSISValidSubsequence l limit) (MSISSubsequenceSum l) ans"

definition MSISMaximum :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "MSISMaximum l ans \<longleftrightarrow> MSISPrefix l (Zlength l) ans"

definition MSISValidSubsequenceEndingAt :: "int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "MSISValidSubsequenceEndingAt l i idxs \<longleftrightarrow>
    (0 \<le> i \<and> i < Zlength l) \<and> MSISValidSubsequence l (i+1) idxs \<and>
    (\<exists>prefix. idxs = prefix@[i])"

definition MSISEndingAt :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MSISEndingAt l i ans \<longleftrightarrow>
    max_value_of_subset (\<le>) (MSISValidSubsequenceEndingAt l i) (MSISSubsequenceSum l) ans"

definition MSISDPTablePrefixFacts :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "MSISDPTablePrefixFacts l dp hi \<longleftrightarrow>
    (1 \<le> hi \<and> hi \<le> Zlength l) \<and> Zlength dp = hi \<and>
    (\<forall>k. 0 \<le> k \<and> k < hi \<longrightarrow>
      MSISEndingAt l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000)"

definition MSISInnerCandidate :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MSISInnerCandidate l dp i scanned candidate \<longleftrightarrow>
    candidate = Znth i l 0 \<or> (\<exists>k. (0 \<le> k \<and> k < scanned) \<and>
      Znth k l 0 < Znth i l 0 \<and> candidate = Znth k dp 0 + Znth i l 0)"

definition MSISInnerProgressFacts :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MSISInnerProgressFacts l dp i scanned \<longleftrightarrow>
    (1 \<le> i \<and> i < Zlength l) \<and> (0 \<le> scanned \<and> scanned \<le> i) \<and>
    Zlength dp = i+1 \<and>
    (\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow>
      MSISEndingAt l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000) \<and>
    max_value_of_subset (\<le>) (MSISInnerCandidate l dp i scanned) (\<lambda>x. x) (Znth i dp 0) \<and>
    1 \<le> Znth i dp 0 \<and> Znth i dp 0 \<le> (i+1)*10000"

definition MSISBestSoFarFacts :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MSISBestSoFarFacts l limit ans \<longleftrightarrow>
    (1 \<le> limit \<and> limit \<le> Zlength l) \<and> MSISPrefix l limit ans"

context
begin

private lemma maximum_iff:
  "max_value_of_subset (\<le>) P f n \<longleftrightarrow>
    (\<exists>x. P x \<and> f x = n) \<and> (\<forall>x. P x \<longrightarrow> f x \<le> n)"
  unfolding max_value_of_subset_def max_object_of_subset_def by auto

private lemma nth_snoc_old:
  assumes "0 \<le> k" "k < Zlength xs"
  shows "Znth k (xs@[x]) d = Znth k xs d"
proof -
  have B: "nat k < length xs" using assms by simp
  show ?thesis using B by (simp add: Positional.Znth_def nth_append)
qed

private lemma nth_snoc_last: "Znth (Zlength xs) (xs@[x]) d = x"
  by (simp add: Positional.Znth_def nth_append)

declare nth_snoc_last[unfolded Zlength_def, simp]

private lemma nth_in_set:
  assumes K: "0 \<le> k" "k < Zlength xs"
  shows "Znth k xs d \<in> set xs"
proof -
  have B: "nat k < length xs" using K by simp
  show ?thesis using B by (simp add: Positional.Znth_def)
qed

private lemma values_snoc:
  assumes S: "MSISStrictlyIncreasingValues l xs"
    and X: "\<And>x. x \<in> set xs \<Longrightarrow> Znth x l 0 < Znth i l 0"
  shows "MSISStrictlyIncreasingValues l (xs@[i])"
proof (unfold MSISStrictlyIncreasingValues_def, intro allI impI)
  fix p q :: int
  assume H: "0 \<le> p \<and> p < q \<and> q < Zlength (xs@[i])"
  show "Znth (Znth p (xs@[i]) 0) l 0 < Znth (Znth q (xs@[i]) 0) l 0"
  proof (cases "q < Zlength xs")
    case True
    with H S show ?thesis by (simp add: nth_snoc_old MSISStrictlyIncreasingValues_def)
  next
    case False
    have Q: "q = Zlength xs" and P: "p < Zlength xs" using H False by auto
    show ?thesis using X[OF nth_in_set[of p xs 0]] H P
      by (simp add: Q nth_snoc_last nth_snoc_old)
  qed
qed

private lemma values_prefix:
  assumes T: "MSISStrictlyIncreasingValues l (xs@[x])"
  shows "MSISStrictlyIncreasingValues l xs"
proof (unfold MSISStrictlyIncreasingValues_def, intro allI impI)
  fix p q :: int assume H: "0 \<le> p \<and> p < q \<and> q < Zlength xs"
  have "Znth (Znth p (xs@[x]) 0) l 0 < Znth (Znth q (xs@[x]) 0) l 0"
    using T H unfolding MSISStrictlyIncreasingValues_def by (auto; linarith)
  then show "Znth (Znth p xs 0) l 0 < Znth (Znth q xs 0) l 0"
    using H by (simp add: nth_snoc_old)
qed

private lemma sum_snoc:
  "MSISSubsequenceSum l (xs@[i]) = MSISSubsequenceSum l xs + Znth i l 0"
  unfolding MSISSubsequenceSum_def by (simp add: ListLib.sum_def)

lemma msis_valid_limit_one_singleton__initialization:
  assumes H: "MSISValidSubsequence l 1 idxs"
  shows "idxs = [0]"
proof -
  have N: "idxs \<noteq> []" and A: "\<forall>x\<in>set idxs. x=0" and M: "mono_inc idxs"
    using H unfolding MSISValidSubsequence_def by (auto simp: list_all_iff)
  obtain x xs where S: "idxs = x#xs" using N by (cases idxs) auto
  have X: "x=0" using A S by auto
  have "xs=[]"
  proof (rule ccontr)
    assume "xs\<noteq>[]"
    then obtain y ys where Y: "xs=y#ys" by (cases xs) auto
    have "x<y" using M S Y by (simp add: mono_inc_cons)
    moreover have "y=0" using A S Y by auto
    ultimately show False using X by simp
  qed
  then show ?thesis using S X by simp
qed

lemma msis_initial_semantics__initialization:
  assumes L: "0 < Zlength l"
  shows "MSISEndingAt l 0 (Znth 0 l 0) \<and> MSISPrefix l 1 (Znth 0 l 0)"
proof -
  have V: "MSISValidSubsequence l 1 [0]"
    unfolding MSISValidSubsequence_def MSISStrictlyIncreasingValues_def
    using L by (cases l) (auto simp: mono_inc_single)
  have S: "MSISSubsequenceSum l [0] = Znth 0 l 0"
    unfolding MSISSubsequenceSum_def by (simp add: ListLib.sum_def)
  have U: "\<And>xs. MSISValidSubsequence l 1 xs \<Longrightarrow> xs=[0]"
    by (rule msis_valid_limit_one_singleton__initialization)
  have EV: "MSISValidSubsequenceEndingAt l 0 [0]"
    using V L unfolding MSISValidSubsequenceEndingAt_def by auto
  have PB: "\<forall>xs. MSISValidSubsequence l 1 xs \<longrightarrow> MSISSubsequenceSum l xs \<le> Znth 0 l 0"
  proof (intro allI impI)
    fix xs assume X: "MSISValidSubsequence l 1 xs"
    show "MSISSubsequenceSum l xs \<le> Znth 0 l 0" using S by (simp only: U[OF X])
  qed
  have EB: "\<forall>xs. MSISValidSubsequenceEndingAt l 0 xs \<longrightarrow> MSISSubsequenceSum l xs \<le> Znth 0 l 0"
    using PB unfolding MSISValidSubsequenceEndingAt_def by auto
  have EP: "\<exists>xs. MSISValidSubsequence l 1 xs \<and> MSISSubsequenceSum l xs=Znth 0 l 0"
    by (intro exI[of _ "[0]"] conjI V S)
  have EE: "\<exists>xs. MSISValidSubsequenceEndingAt l 0 xs \<and> MSISSubsequenceSum l xs=Znth 0 l 0"
    by (intro exI[of _ "[0]"] conjI EV S)
  show ?thesis unfolding MSISEndingAt_def MSISPrefix_def maximum_iff
    using EE EB EP PB by (intro conjI)
qed

lemma msis_inner_progress_zero__initialization:
  assumes T: "MSISDPTablePrefixFacts l d i" and I: "1 \<le> i \<and> i < Zlength l"
    and B: "1 \<le> Znth i l 0 \<and> Znth i l 0 \<le> 10000"
  shows "MSISInnerProgressFacts l (d@[Znth i l 0]) i 0"
proof -
  have D: "Zlength d = i" using T unfolding MSISDPTablePrefixFacts_def by blast
  have N: "Znth i (d@[Znth i l 0]) 0 = Znth i l 0" using D nth_snoc_last by metis
  have C: "\<And>v. MSISInnerCandidate l (d@[Znth i l 0]) i 0 v \<longleftrightarrow> v=Znth i l 0"
    unfolding MSISInnerCandidate_def by auto
  show ?thesis using T I B D N unfolding MSISInnerProgressFacts_def MSISDPTablePrefixFacts_def
    by (auto simp: C maximum_iff nth_snoc_old; linarith)
qed

lemma msis_inner_progress_entry_bound__inner_transitions:
  "MSISInnerProgressFacts l dp i scanned \<Longrightarrow> 0 \<le> k \<and> k < i \<Longrightarrow>
    1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000"
  unfolding MSISInnerProgressFacts_def by blast

lemma max_value_of_subset_insert__inner_transitions:
  fixes P :: "int \<Rightarrow> bool"
  assumes M: "max_value_of_subset (\<le>) P (\<lambda>y. y) best"
  shows "(x \<le> best \<longrightarrow> max_value_of_subset (\<le>) (\<lambda>y. P y \<or> y=x) (\<lambda>y. y) best) \<and>
    (best < x \<longrightarrow> max_value_of_subset (\<le>) (\<lambda>y. P y \<or> y=x) (\<lambda>y. y) x)"
  using M unfolding maximum_iff by (auto; linarith)

lemma msis_inner_candidate_step__inner_transitions:
  "0 \<le> j \<and> j < i \<Longrightarrow>
    (MSISInnerCandidate l dp i (j+1) candidate \<longleftrightarrow>
      MSISInnerCandidate l dp i j candidate \<or>
      (Znth j l 0 < Znth i l 0 \<and> candidate = Znth j dp 0+Znth i l 0))"
proof -
  assume J: "0 \<le> j \<and> j < i"
  have R: "\<And>k::int. k<j+1 \<longleftrightarrow> k<j \<or> k=j" by linarith
  show ?thesis using J unfolding MSISInnerCandidate_def R by blast
qed

lemma replace_Znth_inner_progress_step__inner_transitions:
  assumes H: "MSISInnerProgressFacts l dp i j" and J: "0 \<le> j \<and> j < i"
    and V: "Znth j l 0 < Znth i l 0" and G: "Znth i dp 0 < Znth j dp 0+Znth i l 0"
    and B: "1 \<le> Znth i l 0 \<and> Znth i l 0 \<le> 10000"
  shows "MSISInnerProgressFacts l (replace_Znth i (Znth j dp 0+Znth i l 0) dp) i (j+1)"
proof -
  have I: "1 \<le> i" and L: "Zlength dp = i+1"
    and P: "\<forall>k. 0 \<le> k \<and> k<i \<longrightarrow> MSISEndingAt l k (Znth k dp 0) \<and>
      1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000"
    and M: "max_value_of_subset (\<le>) (MSISInnerCandidate l dp i j) (\<lambda>x. x) (Znth i dp 0)"
    using H unfolding MSISInnerProgressFacts_def by blast+
  let ?d = "replace_Znth i (Znth j dp 0+Znth i l 0) dp"
  have D: "\<And>k. 0 \<le> k \<Longrightarrow> k<i \<Longrightarrow> Znth k ?d 0 = Znth k dp 0"
    by (rule Znth_replace_Znth_Diff; use I L in auto)
  have N: "Znth i ?d 0 = Znth j dp 0+Znth i l 0"
    by (rule Znth_replace_Znth_Same; use I L in auto)
  have C: "\<And>v. MSISInnerCandidate l ?d i (j+1) v \<longleftrightarrow>
    MSISInnerCandidate l dp i j v \<or> v=Znth j dp 0+Znth i l 0"
    unfolding msis_inner_candidate_step__inner_transitions[OF J]
    using J V by (auto simp: MSISInnerCandidate_def D)
  have LD: "Zlength ?d = i+1" using L by (simp add: replace_Znth_def replace_nth_def)
  have MN: "max_value_of_subset (\<le>) (MSISInnerCandidate l ?d i (j+1)) (\<lambda>x. x) (Znth i ?d 0)"
    using M G by (auto simp: maximum_iff C N)
  have BN: "1 \<le> Znth i ?d 0 \<and> Znth i ?d 0 \<le> (i+1)*10000"
    using P[rule_format, of j] J B by (simp add: N; linarith)
  show ?thesis using H J LD MN BN unfolding MSISInnerProgressFacts_def
    by (auto simp: D)
qed

lemma msis_inner_progress_skip_dominated__inner_transitions:
  assumes H: "MSISInnerProgressFacts l dp i j" and J: "0 \<le> j \<and> j<i"
    and V: "Znth j l 0 < Znth i l 0" and G: "Znth j dp 0+Znth i l 0 \<le> Znth i dp 0"
  shows "MSISInnerProgressFacts l dp i (j+1)"
  using H J V G unfolding MSISInnerProgressFacts_def
    by (auto simp: maximum_iff msis_inner_candidate_step__inner_transitions[OF J])

lemma msis_inner_progress_skip_nonincreasing__inner_transitions:
  assumes H: "MSISInnerProgressFacts l dp i j" and J: "0 \<le> j \<and> j<i"
    and V: "Znth i l 0 \<le> Znth j l 0"
  shows "MSISInnerProgressFacts l dp i (j+1)"
  using H J V unfolding MSISInnerProgressFacts_def
    by (auto simp: maximum_iff msis_inner_candidate_step__inner_transitions[OF J])

lemma msis_znth_app_singleton_old__outer_transitions:
  fixes xs :: "int list"
  shows "0 \<le> k \<and> k < Zlength xs \<Longrightarrow> Znth k (xs@[x]) 0 = Znth k xs 0"
  by (simp add: nth_snoc_old)

lemma msis_znth_app_singleton_last__outer_transitions:
  fixes xs :: "int list"
  shows "Znth (Zlength xs) (xs@[x]) 0 = x"
  by (rule nth_snoc_last)

lemma msis_valid_ending_singleton__outer_transitions:
  "0 \<le> i \<and> i < Zlength l \<Longrightarrow> MSISValidSubsequenceEndingAt l i [i]"
  unfolding MSISValidSubsequenceEndingAt_def MSISValidSubsequence_def MSISStrictlyIncreasingValues_def
  by (auto simp: mono_inc_single)

lemma msis_valid_ending_extend__outer_transitions:
  assumes E: "MSISValidSubsequenceEndingAt l k idxs" and I: "0 \<le> i \<and> i < Zlength l"
    and K: "k < i" and V: "Znth k l 0 < Znth i l 0"
  shows "MSISValidSubsequenceEndingAt l i (idxs@[i]) \<and>
    MSISSubsequenceSum l (idxs@[i]) = MSISSubsequenceSum l idxs+Znth i l 0"
proof -
  obtain prefix where S: "idxs = prefix@[k]" using E
    unfolding MSISValidSubsequenceEndingAt_def by blast
  have A: "list_all (\<lambda>x. 0 \<le> x \<and> x < k+1) idxs"
    and M: "mono_inc idxs" and T: "MSISStrictlyIncreasingValues l idxs"
    using E unfolding MSISValidSubsequenceEndingAt_def MSISValidSubsequence_def by blast+
  have B: "\<And>x. x \<in> set idxs \<Longrightarrow> 0 \<le> x \<and> x \<le> k"
    using A by (auto simp: list_all_iff)
  have TV: "\<And>x. x \<in> set idxs \<Longrightarrow> Znth x l 0 < Znth i l 0"
  proof -
    fix x assume X: "x \<in> set idxs"
    show "Znth x l 0 < Znth i l 0"
    proof (cases "x=k")
      case True then show ?thesis using V by simp
    next
      case False
      obtain n where NN: "n<length idxs" "idxs!n=x" using X
        by (auto simp: in_set_conv_nth)
      have P: "0 \<le> int n" "int n<Zlength idxs" "Znth (int n) idxs 0=x"
        using NN by (simp_all add: Positional.Znth_def)
      have LAST: "Znth (Zlength idxs-1) idxs 0=k" using S by (simp add: nth_snoc_last)
      have NE: "int n \<noteq> Zlength idxs-1" using P(3) LAST False by metis
      have PL: "int n < Zlength idxs-1" using P(2) NE by linarith
      have ORD: "Znth (Znth (int n) idxs 0) l 0 < Znth (Znth (Zlength idxs-1) idxs 0) l 0"
        by (rule T[unfolded MSISStrictlyIncreasingValues_def, rule_format]; use P PL in linarith)
      have "Znth x l 0 < Znth k l 0" using ORD P(3) LAST by simp
      then show ?thesis using V by linarith
    qed
  qed
  have BI: "\<And>x. x \<in> set idxs \<Longrightarrow> x<i"
  proof -
    fix x assume X: "x \<in> set idxs"
    have "x \<le> k" using B[OF X] by blast
    then show "x<i" using K by linarith
  qed
  have MM: "mono_inc (idxs@[i])"
    using M BI unfolding mono_inc_iff_ind mono_inc_ind_app
    by (auto simp: mono_inc_iff_ind[symmetric] mono_inc_single)
  have TT: "MSISStrictlyIncreasingValues l (idxs@[i])" by (rule values_snoc[OF T TV])
  have AI: "list_all (\<lambda>x. 0 \<le> x \<and> x<i+1) idxs"
  proof (unfold list_all_iff, intro ballI)
    fix x assume X: "x \<in> set idxs"
    show "0 \<le> x \<and> x<i+1" using B[OF X] K by linarith
  qed
  have AA: "list_all (\<lambda>x. 0 \<le> x \<and> x<i+1) (idxs@[i])" using AI I by simp
  show ?thesis using I AA MM TT
    unfolding MSISValidSubsequenceEndingAt_def MSISValidSubsequence_def
    by (auto simp: sum_snoc)
qed

lemma msis_valid_ending_split__outer_transitions:
  assumes E: "MSISValidSubsequenceEndingAt l i idxs"
  shows "idxs=[i] \<or> (\<exists>prefix k. idxs=prefix@[i] \<and>
    MSISValidSubsequenceEndingAt l k prefix \<and> k<i \<and> Znth k l 0<Znth i l 0 \<and>
    MSISSubsequenceSum l idxs=MSISSubsequenceSum l prefix+Znth i l 0)"
proof -
  obtain before where S: "idxs=before@[i]" using E
    unfolding MSISValidSubsequenceEndingAt_def by blast
  have I: "0 \<le> i" "i<Zlength l"
    and A: "list_all (\<lambda>x. 0 \<le> x \<and> x<i+1) idxs"
    and M: "mono_inc idxs" and T: "MSISStrictlyIncreasingValues l idxs"
    using E unfolding MSISValidSubsequenceEndingAt_def MSISValidSubsequence_def by blast+
  show ?thesis
  proof (cases before rule: rev_cases)
    case Nil then show ?thesis using S by simp
  next
    case (snoc bs k)
    have B: "list_all (\<lambda>x. 0 \<le> x \<and> x<i+1) before" using A S by simp
    have MB: "mono_inc before" and CROSS: "\<forall>x\<in>set before. x<i"
      using M S by (auto simp: mono_inc_iff_ind mono_inc_ind_app)
    have KP: "0 \<le> k" "k<i" using B CROSS snoc by (auto simp: list_all_iff)
    have C: "\<forall>x\<in>set bs. x<k"
      using MB snoc by (auto simp: mono_inc_iff_ind mono_inc_ind_app)
    have TB: "MSISStrictlyIncreasingValues l before" by (rule values_prefix[OF T[unfolded S]])
    have V: "Znth k l 0<Znth i l 0"
    proof -
      have L: "0 \<le> Zlength before-1" using snoc by simp
      have LB: "Zlength before-1<Zlength before" by simp
      have OLD: "Znth (Zlength before-1) (before@[i]) 0 = Znth (Zlength before-1) before 0"
        by (rule nth_snoc_old[OF L LB])
      have LAST: "Znth (Zlength before-1) before 0=k" using snoc by simp
      have P: "Znth (Zlength before-1) idxs 0=k" using OLD LAST S by metis
      have Q: "Znth (Zlength before) idxs 0=i"
        using S nth_snoc_last[where xs=before and x=i and d=0] by metis
      have RANGE: "0 \<le> Zlength before-1 \<and> Zlength before-1<Zlength before \<and>
        Zlength before<Zlength idxs" using L S by simp
      have "Znth (Znth (Zlength before-1) idxs 0) l 0 < Znth (Znth (Zlength before) idxs 0) l 0"
        by (rule T[unfolded MSISStrictlyIncreasingValues_def, rule_format, OF RANGE])
      then show ?thesis using P Q by simp
    qed
    have ALLK: "\<forall>x\<in>set before. 0 \<le> x \<and> x \<le> k"
    proof (intro ballI)
      fix x assume X: "x\<in>set before"
      have N: "0 \<le> x" using B X by (auto simp: list_all_iff)
      have "x \<le> k"
      proof (cases "x=k")
        case True then show ?thesis by simp
      next
        case False
        have "x\<in>set bs" using X False snoc by simp
        then have "x<k" using C by blast
        then show ?thesis by simp
      qed
      then show "0 \<le> x \<and> x \<le> k" using N by blast
    qed
    have VB: "MSISValidSubsequenceEndingAt l k before"
      using I KP ALLK MB TB snoc
      unfolding MSISValidSubsequenceEndingAt_def MSISValidSubsequence_def
      by (auto simp: list_all_iff)
    show ?thesis using S VB KP V by (auto simp: sum_snoc)
  qed
qed

lemma msis_inner_complete_dp_prefix__outer_transitions:
  assumes H: "MSISInnerProgressFacts l dp i i"
  shows "MSISDPTablePrefixFacts l dp (i+1)"
proof -
  have I: "0 \<le> i \<and> i<Zlength l"
    and P: "\<And>k. 0 \<le> k \<and> k<i \<Longrightarrow> MSISEndingAt l k (Znth k dp 0) \<and>
      1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000"
    and M: "max_value_of_subset (\<le>) (MSISInnerCandidate l dp i i) (\<lambda>x. x) (Znth i dp 0)"
    using H unfolding MSISInnerProgressFacts_def by blast+
  have CV: "\<And>v. MSISInnerCandidate l dp i i v \<Longrightarrow>
    \<exists>idxs. MSISValidSubsequenceEndingAt l i idxs \<and> MSISSubsequenceSum l idxs=v"
  proof -
    fix v assume C: "MSISInnerCandidate l dp i i v"
    from C show "\<exists>idxs. MSISValidSubsequenceEndingAt l i idxs \<and> MSISSubsequenceSum l idxs=v"
    proof (unfold MSISInnerCandidate_def, elim disjE exE conjE)
      assume "v=Znth i l 0" then show ?thesis
        using msis_valid_ending_singleton__outer_transitions[OF I]
        by (intro exI[of _ "[i]"]) (auto simp: MSISSubsequenceSum_def ListLib.sum_def)
    next
      fix k assume K: "0 \<le> k" "k<i" "Znth k l 0<Znth i l 0" "v=Znth k dp 0+Znth i l 0"
      obtain idxs where E: "MSISValidSubsequenceEndingAt l k idxs" "MSISSubsequenceSum l idxs=Znth k dp 0"
        using P[of k] K unfolding MSISEndingAt_def maximum_iff by blast
      show ?thesis using msis_valid_ending_extend__outer_transitions[OF E(1) I K(2,3)] E K by auto
    qed
  qed
  have VC: "\<And>idxs. MSISValidSubsequenceEndingAt l i idxs \<Longrightarrow>
    \<exists>v. MSISInnerCandidate l dp i i v \<and> MSISSubsequenceSum l idxs \<le> v"
  proof -
    fix idxs assume E: "MSISValidSubsequenceEndingAt l i idxs"
    from msis_valid_ending_split__outer_transitions[OF E]
    show "\<exists>v. MSISInnerCandidate l dp i i v \<and> MSISSubsequenceSum l idxs \<le> v"
    proof (elim disjE exE conjE)
      assume "idxs=[i]" then show ?thesis unfolding MSISInnerCandidate_def
        by (intro exI[of _ "Znth i l 0"]) (auto simp: MSISSubsequenceSum_def ListLib.sum_def)
    next
      fix prefix k assume S: "idxs=prefix@[i]" and K:
        "MSISValidSubsequenceEndingAt l k prefix" "k<i" "Znth k l 0<Znth i l 0"
        "MSISSubsequenceSum l idxs=MSISSubsequenceSum l prefix+Znth i l 0"
      have N: "0 \<le> k" using K unfolding MSISValidSubsequenceEndingAt_def by blast
      have "MSISSubsequenceSum l prefix \<le> Znth k dp 0"
        using P[of k] N K unfolding MSISEndingAt_def maximum_iff by blast
      then show ?thesis using N K unfolding MSISInnerCandidate_def
        by (intro exI[of _ "Znth k dp 0+Znth i l 0"]) auto
    qed
  qed
  have BEST: "MSISInnerCandidate l dp i i (Znth i dp 0)"
    and UPPER: "\<And>v. MSISInnerCandidate l dp i i v \<Longrightarrow> v \<le> Znth i dp 0"
    using M unfolding maximum_iff by auto
  obtain best_idxs where BX: "MSISValidSubsequenceEndingAt l i best_idxs"
    "MSISSubsequenceSum l best_idxs=Znth i dp 0" using CV[OF BEST] by blast
  have BOUND: "\<And>idxs. MSISValidSubsequenceEndingAt l i idxs \<Longrightarrow> MSISSubsequenceSum l idxs \<le> Znth i dp 0"
  proof -
    fix idxs assume E: "MSISValidSubsequenceEndingAt l i idxs"
    obtain v where V: "MSISInnerCandidate l dp i i v" "MSISSubsequenceSum l idxs \<le> v"
      using VC[OF E] by blast
    show "MSISSubsequenceSum l idxs \<le> Znth i dp 0" by (rule order_trans[OF V(2) UPPER[OF V(1)]])
  qed
  have END: "MSISEndingAt l i (Znth i dp 0)"
    using BX BOUND unfolding MSISEndingAt_def maximum_iff by blast
  have ALL: "\<forall>k. 0 \<le> k \<and> k<i+1 \<longrightarrow> MSISEndingAt l k (Znth k dp 0) \<and>
      1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000"
  proof (intro allI impI)
    fix k assume K: "0 \<le> k \<and> k<i+1"
    show "MSISEndingAt l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000"
    proof (cases "k<i")
      case True then show ?thesis using P[of k] K by blast
    next
      case False have EQ: "k=i" using K False by linarith
      show ?thesis using H END unfolding EQ MSISInnerProgressFacts_def by blast
    qed
  qed
  show ?thesis using H ALL unfolding MSISDPTablePrefixFacts_def MSISInnerProgressFacts_def by auto
qed

lemma msis_valid_subsequence_extend_limit__outer_transitions:
  "old \<le> new \<Longrightarrow> new \<le> Zlength l \<Longrightarrow>
    MSISValidSubsequence l old idxs \<Longrightarrow> MSISValidSubsequence l new idxs"
  unfolding MSISValidSubsequence_def by (auto simp: list_all_iff; linarith)

lemma msis_valid_prefix_step_cases__outer_transitions:
  assumes I: "0 \<le> i \<and> i<Zlength l" and V: "MSISValidSubsequence l (i+1) idxs"
  shows "MSISValidSubsequence l i idxs \<or> MSISValidSubsequenceEndingAt l i idxs"
proof -
  have N: "idxs\<noteq>[]" using V unfolding MSISValidSubsequence_def by auto
  then obtain before k where S: "idxs=before@[k]" by (cases idxs rule: rev_cases) auto
  have A: "\<forall>x\<in>set idxs. 0 \<le> x \<and> x<i+1" and M: "mono_inc idxs"
    using V unfolding MSISValidSubsequence_def by (auto simp: list_all_iff)
  have K: "0 \<le> k" "k \<le> i" using A S by auto
  have C: "\<forall>x\<in>set before. x<k" using M S
    by (auto simp: mono_inc_iff_ind mono_inc_ind_app)
  show ?thesis
  proof (cases "k=i")
    case True then show ?thesis using I V S unfolding MSISValidSubsequenceEndingAt_def by auto
  next
    case False
    have "\<forall>x\<in>set idxs. x<i" using A C S K False by auto
    then show ?thesis using V I unfolding MSISValidSubsequence_def by (auto simp: list_all_iff)
  qed
qed

lemma msis_prefix_extend_by_ending__outer_transitions:
  assumes H: "MSISBestSoFarFacts l i old" and C: "MSISEndingAt l i current"
  shows "MSISBestSoFarFacts l (i+1) (max old current)"
proof -
  have I: "0 \<le> i \<and> i<Zlength l" using H C
    unfolding MSISBestSoFarFacts_def MSISEndingAt_def maximum_iff MSISValidSubsequenceEndingAt_def by (auto; linarith)
  obtain xs where X: "MSISValidSubsequence l i xs" "MSISSubsequenceSum l xs=old"
    and U: "\<And>zs. MSISValidSubsequence l i zs \<Longrightarrow> MSISSubsequenceSum l zs \<le> old"
    using H unfolding MSISBestSoFarFacts_def MSISPrefix_def maximum_iff by blast
  obtain ys where Y: "MSISValidSubsequenceEndingAt l i ys" "MSISSubsequenceSum l ys=current"
    and W: "\<And>zs. MSISValidSubsequenceEndingAt l i zs \<Longrightarrow> MSISSubsequenceSum l zs \<le> current"
    using C unfolding MSISEndingAt_def maximum_iff by blast
  have XV: "MSISValidSubsequence l (i+1) xs"
    by (rule msis_valid_subsequence_extend_limit__outer_transitions[OF _ _ X(1)]; use I in auto)
  have YV: "MSISValidSubsequence l (i+1) ys"
    using Y unfolding MSISValidSubsequenceEndingAt_def by blast
  have UP: "\<And>zs. MSISValidSubsequence l (i+1) zs \<Longrightarrow> MSISSubsequenceSum l zs \<le> max old current"
    using msis_valid_prefix_step_cases__outer_transitions[OF I] U W by (meson le_max_iff_disj)
  show ?thesis using H X Y XV YV UP I
    unfolding MSISBestSoFarFacts_def MSISPrefix_def maximum_iff
    by (cases "old \<le> current") auto
qed

definition MSISDPTablePrefix :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "MSISDPTablePrefix l dp hi \<longleftrightarrow> (\<forall>k. 0 \<le> k \<and> k<hi \<longrightarrow> MSISEndingAt l k (Znth k dp 0))"

definition MSISInnerProgress :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MSISInnerProgress l dp i scanned \<longleftrightarrow> MSISDPTablePrefix l dp i \<and>
    max_value_of_subset (\<le>) (MSISInnerCandidate l dp i scanned) (\<lambda>x. x) (Znth i dp 0)"

definition MSISBestSoFar :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "MSISBestSoFar l limit ans \<longleftrightarrow> MSISPrefix l limit ans"

lemma msis_table_facts:
  "1 \<le> hi \<and> hi \<le> Zlength l \<Longrightarrow> Zlength dp=hi \<Longrightarrow>
    (\<forall>k. 0 \<le> k \<and> k<hi \<longrightarrow> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000) \<Longrightarrow>
    MSISDPTablePrefix l dp hi \<Longrightarrow> MSISDPTablePrefixFacts l dp hi"
  unfolding MSISDPTablePrefix_def MSISDPTablePrefixFacts_def by blast

lemma msis_table_pure: "MSISDPTablePrefixFacts l dp hi \<Longrightarrow> MSISDPTablePrefix l dp hi"
  unfolding MSISDPTablePrefix_def MSISDPTablePrefixFacts_def by blast

lemma msis_inner_facts:
  "1 \<le> i \<and> i<Zlength l \<Longrightarrow> 0 \<le> j \<and> j \<le> i \<Longrightarrow> Zlength dp=i+1 \<Longrightarrow>
    (\<forall>k. 0 \<le> k \<and> k<i+1 \<longrightarrow> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000) \<Longrightarrow>
    MSISInnerProgress l dp i j \<Longrightarrow> MSISInnerProgressFacts l dp i j"
  unfolding MSISInnerProgress_def MSISInnerProgressFacts_def MSISDPTablePrefix_def by (auto; presburger)

lemma msis_inner_pure: "MSISInnerProgressFacts l dp i j \<Longrightarrow> MSISInnerProgress l dp i j"
  unfolding MSISInnerProgressFacts_def MSISInnerProgress_def MSISDPTablePrefix_def by blast

lemma msis_inner_bounds:
  assumes H: "MSISInnerProgressFacts l dp i j"
  shows "\<forall>k. 0 \<le> k \<and> k<i+1 \<longrightarrow> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000"
proof (intro allI impI)
  fix k assume K: "0 \<le> k \<and> k<i+1"
  show "1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> (k+1)*10000"
  proof (cases "k<i")
    case True then show ?thesis using H K unfolding MSISInnerProgressFacts_def by blast
  next
    case False have EQ: "k=i" using K False by linarith
    show ?thesis using H unfolding EQ MSISInnerProgressFacts_def by blast
  qed
qed

end

end
