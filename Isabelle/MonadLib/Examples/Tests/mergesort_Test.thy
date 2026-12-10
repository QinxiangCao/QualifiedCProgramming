theory mergesort_Test
  imports MonadLib_Examples.mergesort
begin

lemma equal_heads_allow_both_source_steps:
  "merge_body (([x],[x]),[]) () (by_continue (([],[x]),[x])) () \<and>
   merge_body (([x],[x]),[]) () (by_continue (([x],[]),[x])) ()"
  by (simp add: merge_body_def StateRelBasic.choice_def StateRelMonad.bind_def
      StateRelMonad.ret_def StateRelBasic.test'_def)

lemma source_truncated_subtraction_is_preserved:
  "(0::nat) \<le> length ([]::int list) - length [0,1] \<and>
    length ([]::int list) - length [0,1] \<le> 1"
  by simp

lemma arbitrary_input_sorting_correct:
  "mergesortrec xs () ys () \<Longrightarrow> permutation_source xs ys \<and> incr ys"
  using functional_correctness_mergesort[of xs]
  by (auto simp: StateRelHoare.Hoare_def StateRelBasic.ATrue_def source_Permutation_iff)

lemma arbitrary_input_general_sorting_correct:
  "gmergesortrec xs () ys () \<Longrightarrow> permutation_source xs ys \<and> incr ys"
  using functional_correctness_gmergesort[of xs]
  by (auto simp: StateRelHoare.Hoare_def StateRelBasic.ATrue_def source_Permutation_iff)

end
