theory Length_Test
  imports ListLib.Length
begin

lemma append_index_examples:
  "Znth 1 (([10,20] :: int list) @ [30]) 0 = 20"
  "Znth 2 (([10,20] :: int list) @ [30]) 0 = 30"
  by (simp_all add: Znth_def)

lemma replace_length_example:
  "Zlength (replace_Znth 1 7 ([10,20,30] :: int list)) = 3"
  by (simp add: replace_Znth_def replace_nth_def)

lemma split_examples:
  "sublist 0 4 ([0,1,2,3] :: int list) =
    sublist 0 2 [0,1,2,3] @ sublist 2 4 [0,1,2,3]"
  "Nsublist 1 4 ([0,1,2,3,4] :: int list) =
    Nsublist 1 2 [0,1,2,3,4] @ Nsublist 2 4 [0,1,2,3,4]"
  by (simp_all add: sublist_def Nsublist_def)

lemma default_independence_example:
  "Znth 1 ([10,20] :: int list) 0 = Znth 1 [10,20] 99"
  by (rule Znth_indep; simp)

lemma list_extensionality_example:
  assumes "Zlength xs = Zlength ys"
    "\<And>i. 0 \<le> i \<Longrightarrow> i < Zlength xs \<Longrightarrow> Znth i xs d = Znth i ys d"
  shows "xs = ys"
  using assms list_eq_ext[of xs ys d] by blast

lemma nat_and_int_singletons:
  "Nsublist 2 3 ([0,1,2,3] :: int list) = [2]"
  "sublist 2 3 ([0,1,2,3] :: int list) = [2]"
  by (simp_all add: Nsublist_def sublist_def)

end
