theory List_Enumeration
  imports Sum
begin

fun nodup_dec :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "nodup_dec D [] = []"
| "nodup_dec D (x # xs) =
    (if list_ex (D x) xs then nodup_dec D xs else x # nodup_dec D xs)"

lemma nodup_dec_remdups:
  "(\<And>x y. D x y \<longleftrightarrow> x = y) \<Longrightarrow> nodup_dec D xs = remdups xs"
  by (induction xs) (auto simp: list_ex_iff)

lemma remove_dec_remove1:
  assumes D: "\<And>x y. D x y \<longleftrightarrow> x = y" and X: "distinct xs"
  shows "filter (\<lambda>y. \<not> D x y) xs = remove1 x xs"
  using X by (induction xs) (auto simp: D remove1_idem)

end
