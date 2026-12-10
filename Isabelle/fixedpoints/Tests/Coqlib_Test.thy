theory Coqlib_Test
  imports FP.FP_Coqlib
begin

lemma fold_right_map_test:
  "foldr (+) (map (\<lambda>n::nat. n + 1) xs) 0 = foldr (\<lambda>n r. n + 1 + r) xs 0"
  by (induction xs) simp_all

lemma fold_left_map_test:
  "foldl (+) 0 (map (\<lambda>n::nat. n + 1) xs) = foldl (\<lambda>r n. r + n + 1) 0 xs"
proof -
  have "foldl (+) acc (map (\<lambda>n::nat. n + 1) xs) =
      foldl (\<lambda>r n. r + n + 1) acc xs" for acc
    by (induction xs arbitrary: acc) simp_all
  then show ?thesis .
qed

lemma NoDup_append_test:
  "distinct ([a,b] @ [c]) \<longleftrightarrow>
    distinct [a,b] \<and> distinct [c] \<and> (\<forall>x. x \<in> set [a,b] \<and> x \<in> set [c] \<longleftrightarrow> False)"
  by (rule NoDup_app_iff)

end
