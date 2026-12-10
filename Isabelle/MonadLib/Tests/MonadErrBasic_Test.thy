theory MonadErrBasic_Test
  imports MonadLib.MonadErrLoop
begin

definition fail_program :: "('s,'a) MonadErrBasic.program" where
  "fail_program = \<lparr>MonadErr.M.nrm = (\<lambda>_ _ _. False), MonadErr.M.err = (\<lambda>_. True)\<rparr>"

definition both_program :: "(unit,nat) MonadErrBasic.program" where
  "both_program = \<lparr>MonadErr.M.nrm = (\<lambda>_ a _. a=3), MonadErr.M.err = (\<lambda>_. True)\<rparr>"

lemma normal_and_error_can_coexist:
  "MonadErr.nrm both_program () 3 () \<and> MonadErr.err both_program ()"
  by (simp add: both_program_def)

lemma bind_returns_a_different_type:
  "MonadErr.nrm (MonadErr.bind (MonadErr.ret (3::nat))
    (\<lambda>n. MonadErr.ret (n > 0))) True True True"
  by (simp add: MonadErr.bind_def MonadErr.ret_def MonadErr.nrm_nrm_def)

lemma first_segment_error_is_preserved:
  "MonadErr.err (MonadErr.bind (fail_program :: (unit,nat) MonadErrBasic.program)
    (\<lambda>n. MonadErr.ret (n > 0))) ()"
  by (simp add: MonadErr.bind_def fail_program_def)

lemma continuation_error_is_preserved:
  "MonadErr.err (MonadErr.bind (MonadErr.ret (3::nat))
    (\<lambda>_. fail_program :: (unit,bool) MonadErrBasic.program)) ()"
  by (simp add: MonadErr.bind_def MonadErr.ret_def MonadErr.nrm_err_def fail_program_def)

lemma failed_test_and_failed_assert_are_distinct:
  "\<not> MonadErr.nrm (MonadErrBasic.testPure False) () () () \<and>
   \<not> MonadErr.err (MonadErrBasic.testPure False) () \<and>
   \<not> MonadErr.nrm (MonadErrBasic.assert False) () () () \<and>
   MonadErr.err (MonadErrBasic.assert False) ()"
  by (simp add: testPure_def assert_def)

lemma bottom_has_no_normal_or_error_behavior:
  "\<not> MonadErr.nrm (BourbakiWitt.Bot.bot bot_program) () (3::nat) () \<and>
   \<not> MonadErr.err (BourbakiWitt.Bot.bot bot_program :: (unit,nat) MonadErrBasic.program) ()"
  by (simp add: bot_program_def ProgramPO.bot_def)

definition disjoint_channels :: "nat \<Rightarrow> (unit,nat) MonadErrBasic.program" where
  "disjoint_channels n = (if n=0 then MonadErr.ret 3 else fail_program)"

lemma union_channels_have_independent_witnesses:
  "MonadErr.nrm (omega_lub oLub_program disjoint_channels) () 3 () \<and>
   MonadErr.err (omega_lub oLub_program disjoint_channels) () \<and>
   (\<forall>n. \<not> (MonadErr.nrm (disjoint_channels n) () 3 () \<and> MonadErr.err (disjoint_channels n) ()))"
  by (auto simp: oLub_program_def ProgramPO.indexed_union_def disjoint_channels_def
      MonadErr.ret_def fail_program_def intro!: exI[where x=1])

definition reverse_program_order :: "(unit,nat) MonadErrBasic.program Order" where
  "reverse_program_order = \<lparr>order_rel = (\<lambda>x y. ProgramPO.order y x)\<rparr>"

lemma two_order_dictionaries_remain_distinct:
  "order_rel program_order ProgramPO.bot (MonadErr.ret (3::nat)) \<and>
   \<not> order_rel reverse_program_order ProgramPO.bot (MonadErr.ret 3)"
  by (auto simp: program_order_def reverse_program_order_def ProgramPO.order_def
      ProgramPO.bot_def MonadErr.ret_def le_fun_def)

end
