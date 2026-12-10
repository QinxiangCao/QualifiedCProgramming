theory selection_sort_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "AUXLib.ListLib" "AUXLib.MonotonicList" "MaxMinLib.MaxMin"
begin

definition selection_minimum :: "int list \<Rightarrow> int \<Rightarrow> bool" where
  "selection_minimum values result_value \<longleftrightarrow>
    MaxMin.min_value_of_subset (\<le>) (\<lambda>x. x\<in>set values) (\<lambda>x. x) result_value"

lemma selection_minimum_index:
  fixes "values" :: "int list" and lo hi selected :: int
  assumes LO: "0 \<le> lo \<and> lo \<le> selected"
    and HI: "selected < hi \<and> hi \<le> Zlength values"
  shows "selection_minimum (sublist lo hi values) (Znth selected values 0) \<longleftrightarrow>
    (\<forall>index. lo \<le> index \<and> index < hi \<longrightarrow> Znth selected values 0 \<le> Znth index values 0)"
proof -
  let ?xs = "sublist lo hi values"
  have LEN: "Zlength ?xs = hi-lo" by (rule Zlength_sublist) (use LO HI in linarith)+
  have AT: "Znth (i-lo) ?xs 0 = Znth i values 0" if "lo\<le>i" "i<hi" for i
  proof -
    have "Znth (i-lo) ?xs 0 = Znth (i-lo+lo) values 0"
      by (rule Znth_sublist) (use LO that in linarith)+
    then show ?thesis by simp
  qed
  have MEM: "Znth i values 0 \<in> set ?xs" if "lo\<le>i" "i<hi" for i
  proof -
    have B: "nat (i-lo)<length ?xs" using LEN that LO by (simp add: Zlength_def; linarith)
    have "Znth (i-lo) ?xs 0 \<in> set ?xs" using B by (simp add: Znth_def)
    then show ?thesis using AT[OF that] by simp
  qed
  have SELECTED: "Znth selected values 0 \<in> set ?xs" by (rule MEM) (use LO HI in auto)
  show ?thesis
  proof
    assume M: "selection_minimum ?xs (Znth selected values 0)"
    have LOWER: "\<forall>b\<in>set ?xs. Znth selected values 0 \<le> b"
      using M unfolding selection_minimum_def MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def by auto
    show "\<forall>index. lo\<le>index \<and> index<hi \<longrightarrow> Znth selected values 0 \<le> Znth index values 0"
    proof (intro allI impI)
      fix index assume I: "lo\<le>index \<and> index<hi"
      have IN: "Znth index values 0 \<in> set ?xs" by (rule MEM) (use I in auto)
      show "Znth selected values 0 \<le> Znth index values 0" using LOWER IN by blast
    qed
  next
    assume BOUND: "\<forall>index. lo\<le>index \<and> index<hi \<longrightarrow> Znth selected values 0 \<le> Znth index values 0"
    have ALL: "list_all (\<lambda>x. Znth selected values 0 \<le> x) ?xs"
    proof (rule Forall_Znth[where d=0, THEN iffD2])
      show "\<forall>i. 0\<le>i \<and> i<Zlength ?xs \<longrightarrow> Znth selected values 0 \<le> Znth i ?xs 0"
      proof (intro allI impI)
        fix i assume I: "0\<le>i \<and> i<Zlength ?xs"
        have EQ: "Znth i ?xs 0 = Znth (i+lo) values 0"
          by (rule Znth_sublist) (use LO LEN I in auto)
        have RANGE: "lo\<le>i+lo \<and> i+lo<hi" using I LEN by linarith
        have "Znth selected values 0 \<le> Znth (i+lo) values 0" using BOUND RANGE by blast
        then show "Znth selected values 0 \<le> Znth i ?xs 0" using EQ by simp
      qed
    qed
    show "selection_minimum ?xs (Znth selected values 0)"
      using SELECTED ALL unfolding selection_minimum_def MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def
      by (auto simp: list_all_iff)
  qed
qed

definition optimized_selection_sort_result :: "int list \<Rightarrow> int list \<Rightarrow> bool" where
  "optimized_selection_sort_result input output \<longleftrightarrow> mset input = mset output \<and> increasing output"

end
