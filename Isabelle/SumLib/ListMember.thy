theory ListMember
  imports List_Enumeration
begin

definition finite_list_member :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "finite_list_member D xs = nodup_dec D xs"

lemma finite_list_member_valid:
  "(\<And>x y. D x y \<longleftrightarrow> x = y) \<Longrightarrow>
    Finite (\<lambda>x. x \<in> set xs) (finite_list_member D xs)"
  unfolding finite_list_member_def
  by (unfold_locales; simp add: nodup_dec_remdups)

definition finite_list_member' ::
  "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a list" where
  "finite_list_member' D xs P =
    filter (\<lambda>x. if prop_dec (P x) then True else False) (nodup_dec D xs)"

lemma finite_list_member'_valid:
  "(\<And>x y. D x y \<longleftrightarrow> x = y) \<Longrightarrow>
    Finite (\<lambda>x. x \<in> set xs \<and> P x) (finite_list_member' D xs P)"
  unfolding finite_list_member'_def
  by (unfold_locales; simp add: nodup_dec_remdups prop_dec_def)

context
  fixes D :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes D: "\<And>x y. D x y \<longleftrightarrow> x = y"
begin

lemma sum_list_member_remove:
  assumes nd: "distinct xs" and mem: "x \<in> set xs"
  shows "Finite_Operations.sum (finite_list_member D xs) (\<lambda>y. y \<in> set xs) f =
    f x + Finite_Operations.sum (finite_list_member D (filter (\<lambda>y. \<not> D x y) xs))
      (\<lambda>y. y \<in> set (filter (\<lambda>y. \<not> D x y) xs)) f"
proof -
  have R: "filter (\<lambda>y. \<not> D x y) xs = remove1 x xs"
    by (rule remove_dec_remove1[OF D nd])
  show ?thesis
    unfolding Finite_Operations.sum_list_equation finite_list_member_def nodup_dec_remdups[OF D] R
    using sum_list_map_remove1[OF mem, of f] nd
    by (simp add: distinct_remdups_id)
qed

lemma list_sum_map_as_list_member_sum:
  "distinct xs \<Longrightarrow> ListLib.sum (map f xs) =
    Finite_Operations.sum (finite_list_member D xs) (\<lambda>x. x \<in> set xs) f"
  by (simp add: ListLib.sum_def Finite_Operations.sum_list_equation finite_list_member_def
      nodup_dec_remdups[OF D] distinct_remdups_id)

end

end
