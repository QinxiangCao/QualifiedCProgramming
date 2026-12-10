theory General_Completion_Test
  imports ListLib.NoDup ListLib.Presuffix ListLib.IndexedElements
begin

lemma repetition_witness:
  "\<exists>x p q r. [True, False, True] = p @ x # q @ x # r"
  by (rule Nodup_exists_repetition) simp

lemma subset_enumeration_keeps_permutation:
  "\<exists>xss. (\<forall>x \<in> set xss. distinct x \<and> set x \<subseteq> set [True,False]) \<and>
    (\<forall>y. distinct y \<longrightarrow> set y \<subseteq> set [True,False] \<longrightarrow>
      (\<exists>x \<in> set xss. mset x = mset y))"
  by (rule Nodup_all_sublists) simp

context
  includes presuffix_syntax
begin

lemma syntax_and_direction:
  "[1::int,2] is_a_prefix_of [1,2,3]"
  "[2::int,3] is_a_suffix_of [1,2,3]"
  "[2::int] is_a_sublist_of [1,2,3]"
  "\<not> [1::int,3] is_a_sublist_of [1,2,3]"
  by (auto simp: is_prefix_def is_suffix_def is_sublist_def Cons_eq_append_conv)

lemma empty_boundaries:
  "presuffix ([] :: bool list) xs"
  "presuffix xs [] \<longleftrightarrow> xs = []"
  "proper_presuffix ([] :: bool list) xs \<longleftrightarrow> xs \<noteq> []"
  by (simp_all add: nil_presuffix presuffix_nil_iff proper_presuffix_def nil_presuffix)

lemma snoc_and_default:
  "([True] @ [False]) is_a_prefix_of [True, False, True]"
  "is_prefix ([True] @ [False]) [True,False,True] \<longleftrightarrow>
    length [True] < length [True,False,True] \<and> is_prefix [True] [True,False,True] \<and>
    False = rocq_nth (length [True]) [True,False,True] True"
  using is_prefix_snoc_iff[of "[True]" False "[True,False,True]" True]
  by (auto simp: is_prefix_def)

end

lemma indexed_boundaries:
  "is_indexed_elements [True,False,True] [0,2] [True,True]"
  "\<not> is_indexed_elements [True] [-1] [True]"
  "\<not> is_indexed_elements [True] [1] [True]"
  "is_indexed_elements [True,False] [1,1] [False,False]"
  by (simp_all add: is_indexed_elements_def Znth_error_def)

lemma strict_index_order:
  "sincr [-2,0,3]"
  "\<not> sincr [0,0]"
  "\<not> sincr [1,0]"
  by (simp_all add: sincr_def)

lemma subsequence_not_contiguous:
  "is_subsequence [1::int,3] [1,2,3]"
  "\<not> is_subsequence [3::int,1] [1,2,3]"
  "is_subsequence ([]::bool list) []"
  by simp_all

lemma indexed_characterization:
  "is_subsequence xs ys \<longleftrightarrow>
    (\<exists>is. sincr is \<and> is_indexed_elements ys is xs)"
  using is_subsequence_inv is_subsequence_spec by blast



end
