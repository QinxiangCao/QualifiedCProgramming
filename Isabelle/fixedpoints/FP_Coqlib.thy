theory FP_Coqlib
  imports Main
begin

lemma fold_right_map:
  assumes step: "\<And>a b. gB (f1 a b) = f2 (gA a) (gB b)"
  shows "gB (foldr f1 l b) = foldr f2 (map gA l) (gB b)"
  using step by (induction l) simp_all

lemma fold_left_map:
  assumes step: "\<And>a b. gA (f1 a b) = f2 (gA a) (gB b)"
  shows "gA (foldl f1 a l) = foldl f2 (gA a) (map gB l)"
  using step by (induction l arbitrary: a) simp_all

lemma NoDup_app_iff:
  "distinct (l1 @ l2) \<longleftrightarrow>
    distinct l1 \<and> distinct l2 \<and> (\<forall>a. a \<in> set l1 \<and> a \<in> set l2 \<longleftrightarrow> False)"
  by (auto simp: distinct_append)

end
