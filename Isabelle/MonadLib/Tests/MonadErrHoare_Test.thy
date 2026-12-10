theory MonadErrHoare_Test
  imports MonadLib.MonadErrHoare
begin

lemma empty_behavior_is_partially_correct:
  "MonadErrHoare.Hoare (\<lambda>_::nat. True) ProgramPO.bot (\<lambda>_::bool. \<lambda>_. False)"
  by (rule MonadErrHoare.Hoare_bot)

lemma partial_correctness_does_not_require_execution:
  "\<not> (\<exists>a t. MonadErr.nrm (ProgramPO.bot::(nat,bool) program) 0 a t)"
  by (simp add: ProgramPO.bot_def)

lemma failed_assert_is_not_safe:
  "\<not> MonadErrHoare.Hoare (\<lambda>_::nat. True) (MonadErrBasic.assert False) (\<lambda>_ _. True)"
  by (simp add: MonadErrHoare.Hoare_def MonadErrBasic.assert_def)

lemma failed_test_is_partially_correct:
  "MonadErrHoare.Hoare (\<lambda>_::nat. True) (testPure False) (\<lambda>_ _. False)"
  by (simp add: MonadErrHoare.Hoare_def testPure_def)

lemma normal_results_do_not_cancel_errors:
  "\<not> MonadErrHoare.Hoare (\<lambda>_::nat. True)
    (\<lparr>MonadErr.M.nrm = (\<lambda>_ (a::bool) _. a), MonadErr.M.err = (\<lambda>_. True)\<rparr>)
    (\<lambda>_ _. True)"
  by (simp add: MonadErrHoare.Hoare_def)

lemma recursion_rule_needs_only_invariant_preservation:
  assumes "\<And>W. MonadErrHoare.Hoare P W Q \<Longrightarrow> MonadErrHoare.Hoare P (F W) Q"
  shows "MonadErrHoare.Hoare P (program_Rec F) Q"
  unfolding OmegaFix_Operations.Rec_def
  by (rule MonadErrHoare.Hoare_BW_fix_prog[OF assms])

end
