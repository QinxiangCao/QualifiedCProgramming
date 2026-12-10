theory P003_1438A_specific_tastes_of_andre_proof_lib imports P003_1438A_specific_tastes_of_andre_goal begin

lemma perfect_ones__result:
  assumes nonneg: "0 \<le> n" and len: "Zlength a = n"
    and ones: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> Znth k a 0 = 1"
  shows "P003_1438A_specific_tastes_of_andre_lib.Spec n a"
proof -
  have length_a: "length a = nat n" using len by (simp add: Zlength_def)
  have nth_a: "a ! j = 1" if "j < length a" for j
  proof -
    have "0 \<le> int j \<and> int j < n" using that len by (simp add: Zlength_def)
    from ones[rule_format, OF this] that show ?thesis by (simp add: Znth_def)
  qed
  have eq: "a = replicate (nat n) (1::int)"
    by (rule nth_equalityI) (use length_a nth_a in auto)
  have sum_ones: "foldr (+) (replicate m (1::int)) 0 = int m" for m
    by (induction m) simp_all
  have segments: "(r-l) dvd foldr (+) (sublist l r a) 0"
    if bounds: "(0 \<le> l \<and> l < r) \<and> r \<le> n" for l r
  proof -
    have lr: "0 \<le> l" "l \<le> r" "r \<le> n" using bounds by auto
    have rnonneg: "0 \<le> r" using lr by linarith
    have rbound: "nat r \<le> nat n" by (rule nat_mono[OF lr(3)])
    have natbound: "nat l \<le> nat r" by (rule nat_mono[OF lr(2)])
    have diff: "int (nat r - nat l) = r-l" using lr(1) rnonneg natbound by (simp add: of_nat_diff)
    have sub: "sublist l r a = replicate (nat r - nat l) (1::int)"
      using rbound by (simp only: eq sublist_def take_replicate drop_replicate min_absorb1)
    have "foldr (+) (sublist l r a) 0 = r-l"
      by (simp only: sub sum_ones diff)
    then show ?thesis by simp
  qed
  have bounded: "list_all (\<lambda>x. 1 \<le> x \<and> x \<le> 100) a"
    by (simp add: eq list_all_iff)
  show ?thesis using len bounded segments
    unfolding P003_1438A_specific_tastes_of_andre_lib.Spec_def
      P003_1438A_specific_tastes_of_andre_lib.Perfect_def by blast
qed

lemma append_one__andre_migration:
  fixes written :: "int list" and i :: int
  assumes len: "Zlength written = i"
    and old: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k written 0 = 1"
  shows "\<forall>k. 0 \<le> k \<and> k < i + 1 \<longrightarrow> Znth k (written @ [1]) 0 = 1"
proof (intro allI impI)
  fix k assume bound: "0 \<le> k \<and> k < i + 1"
  show "Znth k (written @ [1]) 0 = 1"
  proof (cases "k < i")
    case True
    have lookup_value: "Znth k written 0 = 1" using old bound True by blast
    have index: "nat k < length written" using bound True len by simp
    show ?thesis using lookup_value index by (simp add: Znth_def nth_append)
  next
    case False
    have ki: "k = i" using bound False by linarith
    have index: "nat i = length written" using len by simp
    show ?thesis by (simp add: Znth_def nth_append ki index)
  qed
qed

end
