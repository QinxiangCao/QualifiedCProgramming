theory FunAssertion_Test
  imports SimpleC_SL.FunAssertion
begin

context SL
begin

lemma zero_parameters: "ParamTuple_wf [] xs \<longleftrightarrow> xs = []"
  by (simp add: ParamTuple_empty)

lemma wrong_parameter_length:
  "\<not> ParamTuple_wf [CT_basic CT_bool] []"
  by (simp add: ParamTuple_wf_def)

lemma void_and_integer_are_distinct:
  "RetType_wf (CT_basic CT_void) VoidResult \<and>
    \<not> RetType_wf (CT_basic CT_void) (IntResult 0) \<and>
    \<not> RetType_wf (CT_basic CT_bool) VoidResult"
  by simp

lemma qualified_result_names:
  "FunAssertion.SL.RetType.IntResult 0 = IntResult 0"
  "FunAssertion.SL.RetType.VoidResult = VoidResult"
  by simp_all

lemma invalid_input_has_no_behavior:
  "\<not> ParamTuple_wf (fst s) xs \<Longrightarrow>
    \<not> MonadErr.nrm (normalize_FunSem s F xs) m r m' \<and>
    \<not> MonadErr.err (normalize_FunSem s F xs) m"
  by (simp add: normalize_FunSem_def)

lemma invalid_return_has_no_normal_result:
  "\<not> RetType_wf (snd s) r \<Longrightarrow>
    \<not> MonadErr.nrm (normalize_FunSem s F xs) m r m'"
  by (simp add: normalize_FunSem_def)

lemma same_arity_different_signatures:
  defines "s1 \<equiv> ([CT_basic CT_bool], CT_basic CT_bool)"
    and "s2 \<equiv> ([CT_pointer (CT_basic CT_bool)], CT_basic CT_bool)"
  shows "lookup (update_FunEnv env s1 p (Some F)) s2 p = lookup env s2 p"
  by (rule lookup_update_other) (simp add: s1_def s2_def)

lemma shared_environment:
  "join a b c \<Longrightarrow> st_chi a = st_chi b \<and> st_chi c = st_chi a"
  by (auto simp: join_def)

lemma independent_environments_cannot_join:
  "st_chi a \<noteq> st_chi b \<Longrightarrow> \<not> join a b c"
  by (auto simp: join_def)

lemma raw_Hoare_keeps_result_polymorphic:
  "st \<in> HoareExpr_raw P (MonadErr.ret result) Q \<longleftrightarrow>
    (\<forall>m. \<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> P \<longrightarrow>
      \<lparr>st_mem=m,st_chi=st_chi st\<rparr> \<in> Q result)"
  by (auto simp: HoareExpr_raw_def Hoare_def MonadErr.ret_def)

end
end
