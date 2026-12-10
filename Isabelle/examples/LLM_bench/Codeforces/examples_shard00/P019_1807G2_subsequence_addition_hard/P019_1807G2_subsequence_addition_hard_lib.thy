theory P019_1807G2_subsequence_addition_hard_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "SpecHelpers"
begin

definition OneSubsequenceAddition :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "OneSubsequenceAddition before after \<longleftrightarrow>
    (\<exists>chosen prefix suffix.
      0 < Zlength before \<and>
      (\<exists>i. 0 \<le> i \<and> i < Zlength before \<and> chosen i) \<and>
      before = prefix @ suffix \<and>
      after = prefix @
        [Finite_Operations.sum (finite_Z_range' 0 (Zlength before) chosen)
          (\<lambda>i. 0 \<le> i \<and> i < Zlength before \<and> chosen i)
          (\<lambda>i. Znth i before 0)] @ suffix)"

definition Pre :: "int list \<Rightarrow> bool" where
  "Pre final \<longleftrightarrow> 1 \<le> Zlength final \<and> Zlength final \<le> 200000 \<and>
    list_all (\<lambda>x. 1 \<le> x \<and> x \<le> 200000) final"

definition Spec :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "Spec final out \<longleftrightarrow> (out = 0 \<or> out = 1) \<and>
    (out = 1 \<longleftrightarrow> rtranclp OneSubsequenceAddition [1] final)"

definition SortedAcceptance :: "int list \<Rightarrow> bool" where
  "SortedAcceptance sorted \<longleftrightarrow> 0 < Zlength sorted \<and>
    Znth 0 sorted 0 = 1 \<and>
    (\<forall>i. 1 \<le> i \<and> i < Zlength sorted \<longrightarrow>
      Znth i sorted 0 \<le> ListLib.sum (sublist 0 i sorted))"
  for sorted

definition PrefixAdditionState :: "int list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "PrefixAdditionState sorted processed total \<longleftrightarrow>
    1 \<le> processed \<and> processed \<le> Zlength sorted \<and>
    total = ListLib.sum (sublist 0 processed sorted) \<and>
    Znth 0 sorted 0 = 1 \<and>
    (\<forall>i. 1 \<le> i \<and> i < processed \<longrightarrow>
      Znth i sorted 0 \<le> ListLib.sum (sublist 0 i sorted))"
  for sorted processed total

definition FullDecisionSpecBridge :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "FullDecisionSpecBridge original sorted \<longleftrightarrow>
    (\<forall>out. Spec original out \<longleftrightarrow>
      (out = 0 \<or> out = 1) \<and> (out = 1 \<longleftrightarrow> SortedAcceptance sorted))"
  for original sorted

lemma sorted_index_bounds_from_permutation__prefix_state:
  fixes input sorted :: "int list" and lo hi :: int
  assumes B: "\<forall>i. 0 \<le> i \<and> i < Zlength input \<longrightarrow> lo \<le> Znth i input 0 \<and> Znth i input 0 \<le> hi"
    and P: "mset input = mset sorted"
  shows "\<forall>i. 0 \<le> i \<and> i < Zlength sorted \<longrightarrow> lo \<le> Znth i sorted 0 \<and> Znth i sorted 0 \<le> hi"
proof -
  have A: "list_all (\<lambda>x. lo \<le> x \<and> x \<le> hi) input"
    by (rule iffD2[OF Forall_Znth[where d=0]]) (fact B)
  have S: "set input = set sorted" using P by (metis set_mset_mset)
  have "list_all (\<lambda>x. lo \<le> x \<and> x \<le> hi) sorted"
    using A S by (simp add: list_all_iff)
  then show ?thesis by (rule iffD1[OF Forall_Znth[where d=0]])
qed

lemma sum_sublist_succ__prefix_state:
  fixes xs :: "int list" and i :: int
  assumes I: "0 \<le> i \<and> i < Zlength xs"
  shows "ListLib.sum (sublist 0 (i+1) xs) = ListLib.sum (sublist 0 i xs) + Znth i xs 0"
proof -
  have E: "sublist 0 (i+1) xs = sublist 0 i xs @ sublist i (i+1) xs"
    by (rule sublist_split) (use I in auto)
  have S: "sublist i (i+1) xs = [Znth i xs 0]"
    by (rule sublist_single) (use I in auto)
  show ?thesis by (simp add: E S ListLib.sum_def)
qed

lemma prefix_state_at_end_sorted_acceptance__decision_results:
  fixes sorted :: "int list" and processed total :: int
  assumes "Zlength sorted \<le> processed" "PrefixAdditionState sorted processed total"
  shows "SortedAcceptance sorted"
proof -
  have L: "0 < Zlength sorted"
    using assms unfolding PrefixAdditionState_def by linarith
  show ?thesis using assms L unfolding PrefixAdditionState_def SortedAcceptance_def by auto
qed

lemma prefix_state_violation_not_sorted_acceptance__decision_results:
  fixes sorted :: "int list" and processed total :: int
  assumes "processed < Zlength sorted" "PrefixAdditionState sorted processed total"
    "Znth processed sorted 0 > total"
  shows "\<not> SortedAcceptance sorted"
  using assms unfolding PrefixAdditionState_def SortedAcceptance_def by auto

end
