theory longest_increasing_subsequence_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
    "AUXLib.MonotonicList" "MaxMinLib.MaxMin_Interface"
begin

definition StrictlyIncreasingValues :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "StrictlyIncreasingValues l idxs \<longleftrightarrow>
    (\<forall>p q. 0 \<le> p \<and> p < q \<and> q < Zlength idxs \<longrightarrow>
      Znth (Znth p idxs 0) l 0 < Znth (Znth q idxs 0) l 0)"

definition ValidIncreasingSubsequence :: "int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "ValidIncreasingSubsequence l limit idxs \<longleftrightarrow>
    0 \<le> limit \<and> limit \<le> Zlength l \<and>
    list_all (\<lambda>idx. 0 \<le> idx \<and> idx < limit) idxs \<and>
    mono_inc idxs \<and> StrictlyIncreasingValues l idxs"

definition ValidIncreasingSubsequenceEndingAt :: "int list \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "ValidIncreasingSubsequenceEndingAt l i idxs \<longleftrightarrow>
    0 \<le> i \<and> i < Zlength l \<and>
    ValidIncreasingSubsequence l (i+1) idxs \<and> (\<exists>prefix. idxs = prefix@[i])"

definition LISPrefix :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "LISPrefix l limit ans \<longleftrightarrow>
    max_value_of_subset (\<le>) (ValidIncreasingSubsequence l limit) Zlength ans"

definition LISLength :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "LISLength l ans \<longleftrightarrow> LISPrefix l (Zlength l) ans"

definition LISEndingAtLength :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "LISEndingAtLength l i ans \<longleftrightarrow>
    max_value_of_subset (\<le>) (ValidIncreasingSubsequenceEndingAt l i) Zlength ans"

definition LISDPTablePrefixFacts :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "LISDPTablePrefixFacts l dp hi \<longleftrightarrow>
    0 \<le> hi \<and> hi \<le> Zlength l \<and> Zlength dp = hi \<and>
    (\<forall>k. 0 \<le> k \<and> k < hi \<longrightarrow>
      LISEndingAtLength l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1)"

definition LISDPInnerCandidate :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "LISDPInnerCandidate l dp i scanned candidate \<longleftrightarrow>
    candidate = 1 \<or> (\<exists>k. 0 \<le> k \<and> k < scanned \<and>
      Znth k l 0 < Znth i l 0 \<and> candidate = Znth k dp 0 + 1)"

definition LISInnerProgressFacts :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "LISInnerProgressFacts l dp i scanned \<longleftrightarrow>
    0 \<le> i \<and> i < Zlength l \<and> 0 \<le> scanned \<and> scanned \<le> i \<and>
    Zlength dp = i+1 \<and>
    (\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow>
      LISEndingAtLength l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1) \<and>
    max_value_of_subset (\<le>) (LISDPInnerCandidate l dp i scanned) (\<lambda>x. x) (Znth i dp 0) \<and>
    1 \<le> Znth i dp 0 \<and> Znth i dp 0 \<le> i+1"

definition LISBestSoFarFacts :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "LISBestSoFarFacts l limit ans \<longleftrightarrow>
    0 \<le> limit \<and> limit \<le> Zlength l \<and>
    ((limit = 0 \<and> ans = 1) \<or> (0 < limit \<and> LISPrefix l limit ans))"

context
begin

private lemma maximum_iff:
  "max_value_of_subset (\<le>) P f n \<longleftrightarrow>
    (\<exists>x. P x \<and> f x = n) \<and> (\<forall>x. P x \<longrightarrow> f x \<le> n)"
  unfolding max_value_of_subset_def max_object_of_subset_def by auto

private lemma nth_snoc_old:
  assumes K: "0 \<le> k" "k < Zlength xs"
  shows "Znth k (xs@[x]) d = Znth k xs d"
proof -
  have B: "nat k < length xs" using K by simp
  show ?thesis using B by (simp add: Positional.Znth_def nth_append)
qed

private lemma nth_snoc_last: "Znth (Zlength xs) (xs@[x]) d = x"
  by (simp add: Znth_def nth_append)

declare nth_snoc_last[unfolded Zlength_def, simp]

private lemma nth_in_set:
  assumes K: "0 \<le> k" "k < Zlength xs"
  shows "Znth k xs d \<in> set xs"
proof -
  have B: "nat k < length xs" using K by simp
  show ?thesis using B by (simp add: Positional.Znth_def)
qed

private lemma values_snoc:
  assumes S: "StrictlyIncreasingValues l xs"
    and X: "\<And>x. x \<in> set xs \<Longrightarrow> Znth x l 0 < Znth i l 0"
  shows "StrictlyIncreasingValues l (xs@[i])"
proof (unfold StrictlyIncreasingValues_def, intro allI impI)
  fix p q :: int
  assume H: "0 \<le> p \<and> p < q \<and> q < Zlength (xs@[i])"
  show "Znth (Znth p (xs@[i]) 0) l 0 < Znth (Znth q (xs@[i]) 0) l 0"
  proof (cases "q < Zlength xs")
    case True
    with H S show ?thesis
      by (simp add: nth_snoc_old StrictlyIncreasingValues_def)
  next
    case False
    have Q: "q = Zlength xs" and P: "p < Zlength xs" using H False by auto
    show ?thesis using X[OF nth_in_set[of p xs 0]] H P
      by (simp add: Q nth_snoc_last nth_snoc_old)
  qed
qed

private lemma values_prefix:
  assumes T: "StrictlyIncreasingValues l (xs@[x])"
  shows "StrictlyIncreasingValues l xs"
proof (unfold StrictlyIncreasingValues_def, intro allI impI)
  fix p q :: int assume H: "0 \<le> p \<and> p < q \<and> q < Zlength xs"
  have "Znth (Znth p (xs@[x]) 0) l 0 < Znth (Znth q (xs@[x]) 0) l 0"
    using T H unfolding StrictlyIncreasingValues_def by (auto; linarith)
  then show "Znth (Znth p xs 0) l 0 < Znth (Znth q xs 0) l 0"
    using H by (simp add: nth_snoc_old)
qed

lemma lis_inner_progress_entry_bound__inner_foundations:
  "LISInnerProgressFacts l dp i scanned \<Longrightarrow> 0 \<le> k \<and> k < i \<Longrightarrow>
    1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1"
  unfolding LISInnerProgressFacts_def by blast

lemma lis_inner_progress_init__inner_foundations:
  assumes T: "LISDPTablePrefixFacts l dp i" and I: "0 \<le> i \<and> i < Zlength l"
  shows "LISInnerProgressFacts l (dp@[1]) i 0"
proof -
  have D: "Zlength dp = i" using T unfolding LISDPTablePrefixFacts_def by blast
  have N: "Znth i (dp@[1]) 0 = 1" using D
    by (metis nth_snoc_last)
  have C: "\<And>v. LISDPInnerCandidate l (dp@[1]) i 0 v \<longleftrightarrow> v = 1"
    unfolding LISDPInnerCandidate_def by auto
  show ?thesis using T I D N
    unfolding LISInnerProgressFacts_def LISDPTablePrefixFacts_def
    by (auto simp: C maximum_iff nth_snoc_old)
qed

lemma lis_inner_progress_take_candidate__inner_transitions:
  assumes H: "LISInnerProgressFacts l dp i j" and J: "0 \<le> j \<and> j < i"
    and V: "Znth j l 0 < Znth i l 0" and G: "Znth i dp 0 < Znth j dp 0 + 1"
  shows "LISInnerProgressFacts l (replace_Znth i (Znth j dp 0 + 1) dp) i (j+1)"
proof -
  have I: "0 \<le> i" and L: "Zlength dp = i+1"
    and P: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow>
      LISEndingAtLength l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1"
    and M: "max_value_of_subset (\<le>) (LISDPInnerCandidate l dp i j) (\<lambda>x. x) (Znth i dp 0)"
    using H unfolding LISInnerProgressFacts_def by blast+
  let ?d = "replace_Znth i (Znth j dp 0 + 1) dp"
  have D: "\<And>k. 0 \<le> k \<Longrightarrow> k < i \<Longrightarrow> Znth k ?d 0 = Znth k dp 0"
    by (rule Znth_replace_Znth_Diff; use I L in auto)
  have N: "Znth i ?d 0 = Znth j dp 0+1"
    by (rule Znth_replace_Znth_Same; use I L in auto)
  have C: "LISDPInnerCandidate l ?d i (j+1) (Znth j dp 0+1)"
    using J V D[of j] unfolding LISDPInnerCandidate_def by auto
  have U: "\<And>v. LISDPInnerCandidate l ?d i (j+1) v \<Longrightarrow> v \<le> Znth j dp 0+1"
  proof -
    fix v assume CV: "LISDPInnerCandidate l ?d i (j+1) v"
    from CV show "v \<le> Znth j dp 0+1"
    proof (unfold LISDPInnerCandidate_def, elim disjE exE conjE)
      assume "v = 1" then show ?thesis using P J by auto
    next
      fix k assume K: "0 \<le> k" "k < j+1" "Znth k l 0 < Znth i l 0" "v = Znth k ?d 0+1"
      have KD: "Znth k ?d 0 = Znth k dp 0" by (rule D; use K J in auto)
      show ?thesis
      proof (cases "k = j")
        case True then show ?thesis using K KD by simp
      next
        case False
        have "LISDPInnerCandidate l dp i j v"
          using K False KD unfolding LISDPInnerCandidate_def by (intro disjI2 exI[of _ k]) auto
        then have "v \<le> Znth i dp 0" using M unfolding maximum_iff by blast
        then show ?thesis using G by linarith
      qed
    qed
  qed
  have LD: "Zlength ?d = i+1" using L
    by (simp add: replace_Znth_def replace_nth_def)
  have PN: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow>
      LISEndingAtLength l k (Znth k ?d 0) \<and> 1 \<le> Znth k ?d 0 \<and> Znth k ?d 0 \<le> k+1"
    using P by (auto simp: D)
  have MN: "max_value_of_subset (\<le>) (LISDPInnerCandidate l ?d i (j+1)) (\<lambda>x. x) (Znth i ?d 0)"
    using C U N unfolding maximum_iff by auto
  have BN: "1 \<le> Znth i ?d 0 \<and> Znth i ?d 0 \<le> i+1"
    using P[rule_format, of j] J N by auto
  show ?thesis using H J LD PN MN BN
    unfolding LISInnerProgressFacts_def by auto
qed

lemma lis_inner_progress_skip_dominated__inner_transitions:
  assumes H: "LISInnerProgressFacts l dp i j" and J: "0 \<le> j \<and> j < i"
    and V: "Znth j l 0 < Znth i l 0" and G: "Znth j dp 0+1 \<le> Znth i dp 0"
  shows "LISInnerProgressFacts l dp i (j+1)"
proof -
  have R: "\<And>k::int. k < j+1 \<longleftrightarrow> k < j \<or> k = j" by linarith
  have C: "\<And>v. LISDPInnerCandidate l dp i (j+1) v \<longleftrightarrow>
      LISDPInnerCandidate l dp i j v \<or> v = Znth j dp 0+1"
    using J V unfolding LISDPInnerCandidate_def R by blast
  show ?thesis using H J G unfolding LISInnerProgressFacts_def
    by (auto simp: maximum_iff C)
qed

lemma lis_inner_progress_skip_nonincreasing__inner_transitions:
  assumes H: "LISInnerProgressFacts l dp i j" and J: "0 \<le> j \<and> j < i"
    and V: "Znth i l 0 \<le> Znth j l 0"
  shows "LISInnerProgressFacts l dp i (j+1)"
proof -
  have R: "\<And>k::int. k < j+1 \<longleftrightarrow> k < j \<or> k = j" by linarith
  have C: "\<And>v. LISDPInnerCandidate l dp i (j+1) v \<longleftrightarrow>
      LISDPInnerCandidate l dp i j v"
    using J V unfolding LISDPInnerCandidate_def R by (blast dest: less_le_trans)
  show ?thesis using H J unfolding LISInnerProgressFacts_def by (auto simp: maximum_iff C)
qed

lemma znth_app_singleton_old__inner_transitions:
  fixes xs :: "int list"
  shows "0 \<le> k \<and> k < Zlength xs \<Longrightarrow> Znth k (xs@[x]) 0 = Znth k xs 0"
  by (simp add: nth_snoc_old)

lemma znth_app_singleton_last__inner_transitions:
  fixes xs :: "int list"
  shows "Znth (Zlength xs) (xs@[x]) 0 = x"
  by (rule nth_snoc_last)

lemma valid_increasing_ending_singleton__inner_transitions:
  "0 \<le> i \<and> i < Zlength l \<Longrightarrow> ValidIncreasingSubsequenceEndingAt l i [i]"
  unfolding ValidIncreasingSubsequenceEndingAt_def ValidIncreasingSubsequence_def
    StrictlyIncreasingValues_def
  by (auto simp: mono_inc_single)

lemma valid_increasing_ending_extend__inner_transitions:
  assumes E: "ValidIncreasingSubsequenceEndingAt l k idxs" and I: "0 \<le> i \<and> i < Zlength l"
    and K: "k < i" and V: "Znth k l 0 < Znth i l 0"
  shows "ValidIncreasingSubsequenceEndingAt l i (idxs@[i]) \<and>
    Zlength (idxs@[i]) = Zlength idxs+1"
proof -
  obtain prefix where S: "idxs = prefix@[k]" using E
    unfolding ValidIncreasingSubsequenceEndingAt_def by blast
  have A: "list_all (\<lambda>x. 0 \<le> x \<and> x < k+1) idxs"
    and M: "mono_inc idxs" and T: "StrictlyIncreasingValues l idxs"
    using E unfolding ValidIncreasingSubsequenceEndingAt_def ValidIncreasingSubsequence_def by blast+
  have B: "\<And>x. x \<in> set idxs \<Longrightarrow> 0 \<le> x \<and> x \<le> k"
    using A by (auto simp: list_all_iff)
  have TV: "\<And>x. x \<in> set idxs \<Longrightarrow> Znth x l 0 < Znth i l 0"
  proof -
    fix x assume X: "x \<in> set idxs"
    show "Znth x l 0 < Znth i l 0"
    proof (cases "x = k")
      case True then show ?thesis using V by simp
    next
      case False
      obtain n where NN: "n < length idxs" "idxs!n = x"
        using X by (auto simp: in_set_conv_nth)
      have P: "0 \<le> int n" "int n < Zlength idxs" "Znth (int n) idxs 0 = x"
        using NN by (simp_all add: Znth_def)
      have LAST: "Znth (Zlength idxs-1) idxs 0 = k" using S by (simp add: nth_snoc_last)
      have NE: "int n \<noteq> Zlength idxs-1" using P(3) LAST False by metis
      have PL: "int n < Zlength idxs-1"
        using P(2) NE by linarith
      have RANGE: "0 \<le> int n \<and> int n < Zlength idxs-1 \<and> Zlength idxs-1 < Zlength idxs"
        using P(1) PL by linarith
      have "Znth x l 0 < Znth k l 0"
        using T[unfolded StrictlyIncreasingValues_def, rule_format, OF RANGE] P(3) LAST by simp
      then show ?thesis using V by linarith
    qed
  qed
  have BI: "\<And>x. x \<in> set idxs \<Longrightarrow> x < i"
  proof -
    fix x assume X: "x \<in> set idxs"
    have "x \<le> k" using B[OF X] by blast
    then show "x < i" using K by linarith
  qed
  have MM: "mono_inc (idxs@[i])"
    using M BI unfolding mono_inc_iff_ind mono_inc_ind_app
    by (auto simp: mono_inc_iff_ind[symmetric] mono_inc_single)
  have TT: "StrictlyIncreasingValues l (idxs@[i])" by (rule values_snoc[OF T TV])
  have AI: "list_all (\<lambda>x. 0 \<le> x \<and> x < i+1) idxs"
  proof (unfold list_all_iff, intro ballI)
    fix x assume X: "x \<in> set idxs"
    show "0 \<le> x \<and> x < i+1" using B[OF X] K by linarith
  qed
  have AA: "list_all (\<lambda>x. 0 \<le> x \<and> x < i+1) (idxs@[i])" using AI I by simp
  show ?thesis using I AA MM TT
    unfolding ValidIncreasingSubsequenceEndingAt_def ValidIncreasingSubsequence_def
    by (auto simp: list_all_iff)
qed

lemma valid_increasing_ending_split__inner_transitions:
  assumes E: "ValidIncreasingSubsequenceEndingAt l i idxs"
  shows "idxs = [i] \<or> (\<exists>prefix k. idxs = prefix@[i] \<and>
    ValidIncreasingSubsequenceEndingAt l k prefix \<and> k < i \<and>
    Znth k l 0 < Znth i l 0 \<and> Zlength idxs = Zlength prefix+1)"
proof -
  obtain before where S: "idxs = before@[i]" using E
    unfolding ValidIncreasingSubsequenceEndingAt_def by blast
  have I: "0 \<le> i" "i < Zlength l"
    and A: "list_all (\<lambda>x. 0 \<le> x \<and> x < i+1) idxs"
    and M: "mono_inc idxs" and T: "StrictlyIncreasingValues l idxs"
    using E unfolding ValidIncreasingSubsequenceEndingAt_def ValidIncreasingSubsequence_def by blast+
  show ?thesis
  proof (cases before rule: rev_cases)
    case Nil then show ?thesis using S by simp
  next
    case (snoc bs k)
    have B: "list_all (\<lambda>x. 0 \<le> x \<and> x < i+1) before"
      using A S by simp
    have MB: "mono_inc before" and CROSS: "\<forall>x\<in>set before. x < i"
      using M S by (auto simp: mono_inc_iff_ind mono_inc_ind_app)
    have KP: "0 \<le> k" "k < i" using B CROSS snoc by (auto simp: list_all_iff)
    have C: "\<forall>x\<in>set bs. x < k"
      using MB snoc by (auto simp: mono_inc_iff_ind mono_inc_ind_app)
    have TB: "StrictlyIncreasingValues l before" by (rule values_prefix[OF T[unfolded S]])
    have V: "Znth k l 0 < Znth i l 0"
    proof -
      have L: "0 \<le> Zlength before-1" using snoc by simp
      have LB: "Zlength before-1 < Zlength before" by simp
      have OLD: "Znth (Zlength before-1) (before@[i]) 0 =
        Znth (Zlength before-1) before 0"
        by (rule nth_snoc_old[OF L LB])
      have LAST: "Znth (Zlength before-1) before 0 = k" using snoc by simp
      have P: "Znth (Zlength before-1) idxs 0 = k"
        using OLD LAST S by metis
      have Q: "Znth (Zlength before) idxs 0 = i"
        using S nth_snoc_last[where xs=before and x=i and d=0] by metis
      have RANGE: "0 \<le> Zlength before-1 \<and> Zlength before-1 < Zlength before \<and>
        Zlength before < Zlength idxs" using L S by simp
      have "Znth (Znth (Zlength before-1) idxs 0) l 0 <
        Znth (Znth (Zlength before) idxs 0) l 0"
        by (rule T[unfolded StrictlyIncreasingValues_def, rule_format, OF RANGE])
      then show ?thesis using P Q by simp
    qed
    have ALLK: "\<forall>x\<in>set before. 0 \<le> x \<and> x \<le> k"
    proof (intro ballI)
      fix x assume X: "x \<in> set before"
      have N: "0 \<le> x" using B X by (auto simp: list_all_iff)
      have "x \<le> k"
      proof (cases "x = k")
        case True then show ?thesis by simp
      next
        case False
        have "x \<in> set bs" using X False snoc by simp
        then have "x < k" using C by blast
        then show ?thesis by simp
      qed
      then show "0 \<le> x \<and> x \<le> k" using N by blast
    qed
    have VB: "ValidIncreasingSubsequenceEndingAt l k before"
      using I KP ALLK MB TB snoc
      unfolding ValidIncreasingSubsequenceEndingAt_def ValidIncreasingSubsequence_def
      by (auto simp: list_all_iff)
    show ?thesis using S VB KP V by auto
  qed
qed

lemma lis_inner_progress_complete__inner_transitions:
  assumes H: "LISInnerProgressFacts l dp i i"
  shows "LISDPTablePrefixFacts l dp (i+1)"
proof -
  have I: "0 \<le> i \<and> i < Zlength l"
    and P: "\<And>k. 0 \<le> k \<and> k < i \<Longrightarrow>
      LISEndingAtLength l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1"
    and M: "max_value_of_subset (\<le>) (LISDPInnerCandidate l dp i i) (\<lambda>x. x) (Znth i dp 0)"
    using H unfolding LISInnerProgressFacts_def by blast+
  have CV: "\<And>v. LISDPInnerCandidate l dp i i v \<Longrightarrow>
    \<exists>idxs. ValidIncreasingSubsequenceEndingAt l i idxs \<and> Zlength idxs = v"
  proof -
    fix v assume C: "LISDPInnerCandidate l dp i i v"
    from C show "\<exists>idxs. ValidIncreasingSubsequenceEndingAt l i idxs \<and> Zlength idxs = v"
    proof (unfold LISDPInnerCandidate_def, elim disjE exE conjE)
      assume "v = 1" then show ?thesis
        using valid_increasing_ending_singleton__inner_transitions[OF I] by auto
    next
      fix k assume K: "0 \<le> k" "k < i" "Znth k l 0 < Znth i l 0" "v = Znth k dp 0+1"
      obtain idxs where E: "ValidIncreasingSubsequenceEndingAt l k idxs" "Zlength idxs = Znth k dp 0"
        using P[of k] K unfolding LISEndingAtLength_def maximum_iff by blast
      show ?thesis using valid_increasing_ending_extend__inner_transitions[OF E(1) I K(2,3)] E K by auto
    qed
  qed
  have VC: "\<And>idxs. ValidIncreasingSubsequenceEndingAt l i idxs \<Longrightarrow>
    \<exists>v. LISDPInnerCandidate l dp i i v \<and> Zlength idxs \<le> v"
  proof -
    fix idxs assume E: "ValidIncreasingSubsequenceEndingAt l i idxs"
    from valid_increasing_ending_split__inner_transitions[OF E]
    show "\<exists>v. LISDPInnerCandidate l dp i i v \<and> Zlength idxs \<le> v"
    proof (elim disjE exE conjE)
      assume "idxs = [i]" then show ?thesis
        unfolding LISDPInnerCandidate_def by (intro exI[of _ 1]) auto
    next
      fix prefix k assume S: "idxs = prefix@[i]" and K:
        "ValidIncreasingSubsequenceEndingAt l k prefix" "k < i"
        "Znth k l 0 < Znth i l 0" "Zlength idxs = Zlength prefix+1"
      have N: "0 \<le> k" using K unfolding ValidIncreasingSubsequenceEndingAt_def by blast
      have "Zlength prefix \<le> Znth k dp 0"
        using P[of k] N K unfolding LISEndingAtLength_def maximum_iff by blast
      then show ?thesis using N K unfolding LISDPInnerCandidate_def
        by (intro exI[of _ "Znth k dp 0+1"]) auto
    qed
  qed
  have BEST: "LISDPInnerCandidate l dp i i (Znth i dp 0)"
    and UPPER: "\<And>v. LISDPInnerCandidate l dp i i v \<Longrightarrow> v \<le> Znth i dp 0"
    using M unfolding maximum_iff by auto
  obtain best_idxs where BX: "ValidIncreasingSubsequenceEndingAt l i best_idxs"
    "Zlength best_idxs = Znth i dp 0" using CV[OF BEST] by blast
  have BOUND: "\<And>idxs. ValidIncreasingSubsequenceEndingAt l i idxs \<Longrightarrow> Zlength idxs \<le> Znth i dp 0"
  proof -
    fix idxs assume E: "ValidIncreasingSubsequenceEndingAt l i idxs"
    obtain v where V: "LISDPInnerCandidate l dp i i v" "Zlength idxs \<le> v"
      using VC[OF E] by blast
    show "Zlength idxs \<le> Znth i dp 0" by (rule order_trans[OF V(2) UPPER[OF V(1)]])
  qed
  have END: "LISEndingAtLength l i (Znth i dp 0)"
    using BX BOUND unfolding LISEndingAtLength_def maximum_iff by blast
  have ALL: "\<forall>k. 0 \<le> k \<and> k < i+1 \<longrightarrow>
    LISEndingAtLength l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1"
  proof (intro allI impI)
    fix k assume K: "0 \<le> k \<and> k < i+1"
    show "LISEndingAtLength l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1"
    proof (cases "k < i")
      case True then show ?thesis using P[of k] K by blast
    next
      case False have EQ: "k = i" using K False by linarith
      show ?thesis using H END unfolding EQ LISInnerProgressFacts_def by blast
    qed
  qed
  show ?thesis using H ALL unfolding LISDPTablePrefixFacts_def LISInnerProgressFacts_def by auto
qed

lemma lis_dp_table_entry_bounds__outer_best_update:
  "LISDPTablePrefixFacts l dp hi \<Longrightarrow> 0 \<le> k \<and> k < hi \<Longrightarrow>
    LISEndingAtLength l k (Znth k dp 0) \<and> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1"
  unfolding LISDPTablePrefixFacts_def by blast

lemma lis_valid_subsequence_extend_limit__outer_best_update:
  "old \<le> new \<Longrightarrow> new \<le> Zlength l \<Longrightarrow>
    ValidIncreasingSubsequence l old idxs \<Longrightarrow> ValidIncreasingSubsequence l new idxs"
  unfolding ValidIncreasingSubsequence_def by (auto simp: list_all_iff; linarith)

lemma lis_valid_prefix_step_cases__outer_best_update:
  assumes I: "0 \<le> i \<and> i < Zlength l"
    and V: "ValidIncreasingSubsequence l (i+1) idxs"
  shows "ValidIncreasingSubsequence l i idxs \<or> ValidIncreasingSubsequenceEndingAt l i idxs"
proof (cases idxs rule: rev_cases)
  case Nil then show ?thesis using I
    unfolding ValidIncreasingSubsequence_def StrictlyIncreasingValues_def
    by (auto simp: mono_inc_nil)
next
  case (snoc prefix k)
  have B: "list_all (\<lambda>x. 0 \<le> x \<and> x < i+1) idxs" and M: "mono_inc idxs"
    using V unfolding ValidIncreasingSubsequence_def by blast+
  have CROSS: "\<forall>x\<in>set prefix. x < k"
    using M snoc by (auto simp: mono_inc_iff_ind mono_inc_ind_app)
  have K: "0 \<le> k \<and> k \<le> i" using B snoc by (auto simp: list_all_iff)
  show ?thesis
  proof (cases "k = i")
    case True then show ?thesis using V I snoc unfolding ValidIncreasingSubsequenceEndingAt_def by blast
  next
    case False then show ?thesis using V B K CROSS I snoc
      unfolding ValidIncreasingSubsequence_def by (auto simp: list_all_iff)
  qed
qed

lemma lis_prefix_empty__outer_best_update: "LISPrefix l 0 0"
proof -
  have E: "ValidIncreasingSubsequence l 0 []"
    unfolding ValidIncreasingSubsequence_def StrictlyIncreasingValues_def by (simp add: mono_inc_nil)
  have Z: "\<And>xs. ValidIncreasingSubsequence l 0 xs \<Longrightarrow> xs = []"
  proof -
    fix xs assume V: "ValidIncreasingSubsequence l 0 xs"
    show "xs = []" using V unfolding ValidIncreasingSubsequence_def by (cases xs) auto
  qed
  show ?thesis using E Z unfolding LISPrefix_def maximum_iff by auto
qed

lemma lis_prefix_step_max__outer_best_update:
  assumes I: "0 \<le> i \<and> i < Zlength l" and O: "LISPrefix l i old"
    and C: "LISEndingAtLength l i current"
  shows "LISPrefix l (i+1) (max old current)"
proof -
  obtain xs where X: "ValidIncreasingSubsequence l i xs" "Zlength xs = old"
    and U: "\<And>ys. ValidIncreasingSubsequence l i ys \<Longrightarrow> Zlength ys \<le> old"
    using O unfolding LISPrefix_def maximum_iff by blast
  obtain ys where Y: "ValidIncreasingSubsequenceEndingAt l i ys" "Zlength ys = current"
    and W: "\<And>zs. ValidIncreasingSubsequenceEndingAt l i zs \<Longrightarrow> Zlength zs \<le> current"
    using C unfolding LISEndingAtLength_def maximum_iff by blast
  have XV: "ValidIncreasingSubsequence l (i+1) xs"
    by (rule lis_valid_subsequence_extend_limit__outer_best_update[OF _ _ X(1)]; use I in auto)
  have YV: "ValidIncreasingSubsequence l (i+1) ys"
    using Y unfolding ValidIncreasingSubsequenceEndingAt_def by blast
  have UPPER: "\<And>zs. ValidIncreasingSubsequence l (i+1) zs \<Longrightarrow> Zlength zs \<le> max old current"
    using lis_valid_prefix_step_cases__outer_best_update[OF I] U W by (meson le_max_iff_disj)
  show ?thesis using X Y XV YV UPPER unfolding LISPrefix_def maximum_iff
    by (cases "old \<le> current") auto
qed

lemma lis_best_so_far_step__outer_best_update:
  "0 \<le> i \<and> i < Zlength l \<Longrightarrow> LISPrefix l i old \<Longrightarrow>
    LISEndingAtLength l i current \<Longrightarrow> LISBestSoFarFacts l (i+1) (max old current)"
  using lis_prefix_step_max__outer_best_update unfolding LISBestSoFarFacts_def by auto

lemma lis_best_so_far_full_implies_length__final_result:
  "0 < limit \<Longrightarrow> Zlength l = limit \<Longrightarrow>
    LISBestSoFarFacts l limit ans \<Longrightarrow> LISLength l ans"
  unfolding LISBestSoFarFacts_def LISLength_def by auto

definition LISDPTablePrefix :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "LISDPTablePrefix l dp hi \<longleftrightarrow>
    (\<forall>k. 0 \<le> k \<and> k < hi \<longrightarrow> LISEndingAtLength l k (Znth k dp 0))"

definition LISInnerProgress :: "int list \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "LISInnerProgress l dp i scanned \<longleftrightarrow> LISDPTablePrefix l dp i \<and>
    max_value_of_subset (\<le>) (LISDPInnerCandidate l dp i scanned) (\<lambda>x. x) (Znth i dp 0)"

definition LISBestSoFar :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "LISBestSoFar l limit ans \<longleftrightarrow>
    (limit = 0 \<and> ans = 1) \<or> (0 < limit \<and> LISPrefix l limit ans)"

lemma lis_table_facts:
  "0 \<le> hi \<and> hi \<le> Zlength l \<Longrightarrow> Zlength dp = hi \<Longrightarrow>
    (\<forall>k. 0 \<le> k \<and> k < hi \<longrightarrow> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1) \<Longrightarrow>
    LISDPTablePrefix l dp hi \<Longrightarrow> LISDPTablePrefixFacts l dp hi"
  unfolding LISDPTablePrefix_def LISDPTablePrefixFacts_def by blast

lemma lis_table_pure: "LISDPTablePrefixFacts l dp hi \<Longrightarrow> LISDPTablePrefix l dp hi"
  unfolding LISDPTablePrefix_def LISDPTablePrefixFacts_def by blast

lemma lis_inner_facts:
  "0 \<le> i \<and> i < Zlength l \<Longrightarrow> 0 \<le> j \<and> j \<le> i \<Longrightarrow> Zlength dp = i+1 \<Longrightarrow>
    (\<forall>k. 0 \<le> k \<and> k < i+1 \<longrightarrow> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1) \<Longrightarrow>
    LISInnerProgress l dp i j \<Longrightarrow> LISInnerProgressFacts l dp i j"
  unfolding LISInnerProgress_def LISInnerProgressFacts_def LISDPTablePrefix_def
  by (auto; presburger)

lemma lis_inner_pure: "LISInnerProgressFacts l dp i j \<Longrightarrow> LISInnerProgress l dp i j"
  unfolding LISInnerProgressFacts_def LISInnerProgress_def LISDPTablePrefix_def by blast

lemma lis_inner_bounds:
  assumes H: "LISInnerProgressFacts l dp i j"
  shows "\<forall>k. 0 \<le> k \<and> k < i+1 \<longrightarrow> 1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1"
proof (intro allI impI)
  fix k assume K: "0 \<le> k \<and> k < i+1"
  show "1 \<le> Znth k dp 0 \<and> Znth k dp 0 \<le> k+1"
  proof (cases "k < i")
    case True then show ?thesis using H K unfolding LISInnerProgressFacts_def by blast
  next
    case False
    have EQ: "k = i" using K False by linarith
    show ?thesis using H unfolding EQ LISInnerProgressFacts_def by blast
  qed
qed

end

end
