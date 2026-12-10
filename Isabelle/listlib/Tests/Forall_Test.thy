theory Forall_Test
  imports ListLib.Forall
begin

lemma split_contract:
  assumes "list_all2 (=) xs ys"
  shows "list_all2 (=) (take n xs) (take n ys) \<and>
    list_all2 (=) (drop n xs) (drop n ys)"
  by (rule Forall2_split[OF assms])

lemma nth_contract:
  "list_all2 (\<lambda>x y. x + 1 = y) [1::nat, 2] [2, 3]"
  by simp

lemma conjunction_contract:
  "list_all2 (\<lambda>x y. x = y \<and> x \<le> y) [1::nat, 2] [1, 2]"
  by simp

lemma forall_cons_contract:
  assumes "list_all (\<lambda>x. x \<in> set (e # l)) xs" and "e \<notin> set xs"
  shows "list_all (\<lambda>x. x \<in> set l) xs"
  by (rule Forall_in_cons[OF assms])

end
