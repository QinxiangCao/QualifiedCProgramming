theory majority_element_lib
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

fun count :: "int \<Rightarrow> int list \<Rightarrow> int" where
  "count m [] = 0"
| "count m (x # xs) = (if x = m then 1 else 0) + count m xs"

definition IsMajorityElement :: "int \<Rightarrow> int list \<Rightarrow> bool" where
  "IsMajorityElement m l \<longleftrightarrow> 2 * Zlength (filter ((=) m) l) > Zlength l"

lemma count_filter: "count m l = Zlength (filter ((=) m) l)"
  by (induction l) (auto simp: Zlength_def)

lemma IsMajorityElement_count:
  "IsMajorityElement m l \<longleftrightarrow> 2 * count m l > int (length l)"
  by (simp add: IsMajorityElement_def count_filter Zlength_def)

definition repeated :: "int \<Rightarrow> int \<Rightarrow> int list" where
  "repeated candidate vote = replicate (nat vote) candidate"

definition MajorityOnReduced :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> bool" where
  "MajorityOnReduced major candidate vote rest \<longleftrightarrow>
    IsMajorityElement major (repeated candidate vote @ rest)"

lemma count_app: "count m (l1 @ l2) = count m l1 + count m l2"
  by (induction l1) auto

lemma count_repeat_nat:
  "count m (replicate n candidate) = (if m = candidate then int n else 0)"
  by (induction n) auto

lemma repeated_nil: "repeated candidate 0 = []"
  by (simp add: repeated_def)

lemma repeat_snoc: "replicate (Suc n) x = replicate n x @ [x]"
  by (induction n) auto

lemma repeated_succ:
  assumes "0 \<le> vote"
  shows "repeated candidate (vote + 1) = repeated candidate vote @ [candidate]"
proof -
  have n: "nat (vote + 1) = Suc (nat vote)" using assms by simp
  show ?thesis unfolding repeated_def n by (rule repeat_snoc)
qed

lemma repeated_pred:
  assumes "0 < vote"
  shows "repeated candidate vote = repeated candidate (vote - 1) @ [candidate]"
  using repeated_succ[of "vote - 1" candidate] assms by simp

lemma majority_on_reduced_init:
  "IsMajorityElement major rest \<Longrightarrow> MajorityOnReduced major candidate 0 rest"
  by (simp add: MajorityOnReduced_def repeated_nil)

lemma majority_on_reduced_reset:
  "IsMajorityElement major (repeated candidate 0 @ a # rest) \<Longrightarrow>
    MajorityOnReduced major a 1 rest"
  by (simp add: MajorityOnReduced_def repeated_def)

lemma majority_on_reduced_same:
  "0 \<le> vote \<Longrightarrow>
    IsMajorityElement major (repeated candidate vote @ candidate # rest) \<Longrightarrow>
    MajorityOnReduced major candidate (vote + 1) rest"
  by (simp add: MajorityOnReduced_def repeated_succ)

lemma majority_on_reduced_cancel:
  assumes "0 < vote" "a \<noteq> candidate"
    "IsMajorityElement major (repeated candidate vote @ a # rest)"
  shows "MajorityOnReduced major candidate (vote - 1) rest"
proof -
  have v: "int (nat vote) = vote" "int (nat (vote - 1)) = vote - 1"
    using assms(1) by simp_all
  show ?thesis
    using assms unfolding MajorityOnReduced_def IsMajorityElement_count repeated_def
    by (simp add: count_app count_repeat_nat v split: if_splits; linarith)
qed

lemma majority_of_repeated_eq:
  "0 \<le> vote \<Longrightarrow> IsMajorityElement major (repeated candidate vote) \<Longrightarrow>
    major = candidate"
  by (auto simp: IsMajorityElement_count repeated_def count_repeat_nat split: if_splits)

lemma app_Znth_suffix_cons:
  fixes l1 l2 :: "int list"
  assumes "i = Zlength l1" "i < Zlength (l1 @ l2)"
  shows "\<exists>h t. l2 = h # t \<and> Znth i (l1 @ l2) d = h"
  using assms by (cases l2) (auto simp: Zlength_def Znth_def nth_append)

end
