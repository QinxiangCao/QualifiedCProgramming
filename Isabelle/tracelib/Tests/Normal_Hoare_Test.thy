theory Normal_Hoare_Test
  imports MonadLib.MonadErrHoarePartial
begin

lemma normal_return_method:
  "Hoare_nrm (\<lambda>_::int. True) (MonadErr.ret (3::nat)) (\<lambda>a s. a=3)"
  by hoare_nrm_auto

lemma normal_choice_method:
  "Hoare_nrm (\<lambda>_::int. True) (choice (MonadErr.ret (3::nat)) (MonadErr.ret 4))
    (\<lambda>a s. a=3 \<or> a=4)"
  by hoare_nrm_auto

lemma normal_assert_failure:
  "Hoare_nrm (\<lambda>_::int. True) (assert False) (\<lambda>(_::unit) _. False)"
  unfolding Hoare_nrm_def assert_def by simp

lemma full_assert_failure_is_not_safe:
  "\<not> Hoare (\<lambda>_::int. True) (assert False) (\<lambda>(_::unit) _. True)"
  unfolding Hoare_def assert_def by simp

lemma normal_bind_method:
  assumes first: "Hoare_nrm P c Q"
    and second: "\<And>a. Hoare_nrm (Q a) (f a) R"
  shows "Hoare_nrm P (MonadErr.bind c f) R"
  apply (hoare_nrm_bind first)
  by (rule second)

lemma normal_pre_method:
  assumes first: "Hoare_nrm P c Q" and pre: "\<And>s. P' s \<Longrightarrow> P s"
  shows "Hoare_nrm P' c Q"
  apply (hoare_nrm_cons_pre first)
  by (rule pre)

lemma normal_bind_wrong_rule_is_rejected:
  assumes first: "Hoare_nrm P c Q" and wrong: True
    and second: "\<And>a. Hoare_nrm (Q a) (f a) R"
  shows "Hoare_nrm P (MonadErr.bind c f) R"
  apply (fails \<open>hoare_nrm_bind wrong\<close>)
  apply (hoare_nrm_bind first)
  by (rule second)

lemma normal_conjunction_residual_order:
  assumes A: "Hoare_nrm P c A" and B: "Hoare_nrm P c B"
  shows "Hoare_nrm P c (\<lambda>a s. A a s \<and> B a s)"
  apply hoare_nrm_conj
  apply (tactic \<open>fn st => if Method.detect_closure_state st orelse Thm.nprems_of st=4
    then all_tac st else error "Normal conjunction must retain four ordered obligations"\<close>)
  apply assumption
  apply (rule A)
  apply assumption
  by (rule B)

lemma normal_conjunction_has_source_atomic_fallback:
  assumes H: "Hoare_nrm P c Q"
  shows "Hoare_nrm P c Q"
  apply hoare_nrm_conj
  apply assumption
  by (rule H)

lemma normal_existential_intro:
  assumes H: "\<And>x. Hoare_nrm (P x) c Q"
  shows "Hoare_nrm (\<lambda>s. \<exists>x. P x s) c Q"
  apply hoare_nrm_intros
  by (rule H)

end
