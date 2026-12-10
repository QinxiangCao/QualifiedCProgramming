theory kmp_Test
  imports MonadLib_Examples.kmp MonadLib_Examples.mergesort
begin

lemma arbitrary_alphabet_table_correct:
  assumes "patn\<noteq>[]"
  shows "MonadErrHoare.Hoare (\<lambda>_. True) (kmp.constr_loop default patn)
    (\<lambda>vn _. kmp.is_prefix_func vn patn \<and> Zlength vn=Zlength patn)"
  by (rule kmp.constr_loop_sound[OF assms])

lemma arbitrary_alphabet_first_match_correct:
  assumes "patn\<noteq>[]" "Zlength vn=Zlength patn" "kmp.is_prefix_func vn patn"
  shows "MonadErrHoare.Hoare (\<lambda>_. True) (kmp.match_loop default patn text vn)
    (\<lambda>res _. case res of Some r \<Rightarrow> kmp.first_occur patn text r
      | None \<Rightarrow> kmp.no_occurance patn text)"
  by (rule kmp.match_loop_sound[OF assms])

lemmas inner_computation = kmp.inner_body_def MonadErr.bind_def MonadErr.nrm_nrm_def
  MonadErr.nrm_err_def MonadErrBasic.assert_def MonadErrBasic.choice_def
  MonadErrBasic.testPure_def MonadErrBasic.test_def MonadErrLoop.break_def
  MonadErrLoop.continue_def MonadErr.ret_def

lemma repeated_symbol_advances:
  "MonadErr.nrm (kmp.inner_body d [x,x] [0,1] x 1) () (by_break 2) ()"
  by (simp add: inner_computation Znth_def)

lemma negative_index_is_error:
  "MonadErr.err (kmp.inner_body d [x] [0] x (-1)) ()"
  by (simp add: inner_computation)

lemma pattern_upper_bound_is_error:
  "MonadErr.err (kmp.inner_body d [x] [0,0] x 1) ()"
  by (simp add: inner_computation)

lemma table_upper_bound_is_error:
  "MonadErr.err (kmp.inner_body d [x,x] [0] x 1) ()"
  by (simp add: inner_computation)

lemma mismatch_follows_table:
  assumes "x\<noteq>y"
  shows "MonadErr.nrm (kmp.inner_body d [x,x] [0,1] y 1) () (by_continue 0) ()"
  using assms by (simp add: inner_computation Znth_def)

lemma zero_mismatch_breaks:
  assumes "x\<noteq>y"
  shows "MonadErr.nrm (kmp.inner_body d [x] [0] y 0) () (by_break 0) ()"
  using assms by (simp add: inner_computation Znth_def)

end
