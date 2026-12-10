theory ConAssertion_Test
  imports SimpleC_SL.ConAssertion
begin

interpretation test_sts: sts "\<lambda>_ _. False" "\<lambda>_. {}" .

lemma token_join_comm:
  "token_set_join a b c \<Longrightarrow> token_set_join b a c"
  by (rule test_sts.token_set_join_comm)

lemma empty_token_valid:
  "test_sts.valid_Lstate \<lparr>s_mem = empty_mem, s_STS = UNIV, s_token = {}\<rparr>"
  by (simp add: test_sts.valid_Lstate_def)

end
