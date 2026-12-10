theory MonadErrHoarePartial_Test
  imports MonadLib.MonadErrHoarePartial
begin

lemma normal_return:
  "Hoare_nrm (\<lambda>_::int. True) (MonadErr.ret (3::nat)) (\<lambda>a s. a=3)"
  by hoare_nrm_step

lemma normal_choice:
  "Hoare_nrm (\<lambda>_::int. True) (choice (MonadErr.ret (3::nat)) (MonadErr.ret 4))
    (\<lambda>a s. a=3 \<or> a=4)"
  by hoare_nrm_auto_s

lemma normal_automatic:
  "Hoare_nrm (\<lambda>_::int. True) (MonadErr.bind (MonadErr.ret (3::nat)) MonadErr.ret) (\<lambda>a s. a=3)"
  by hoare_nrm_auto

lemma normal_false_assertion:
  "Hoare_nrm (\<lambda>_::int. True) (assert False) (\<lambda>(_::unit) _. False)"
  unfolding Hoare_nrm_def assert_def by simp

lemma false_assertion_is_not_safe:
  "\<not> Hoare (\<lambda>_::int. True) (assert False) (\<lambda>(_::unit) _. True)"
  unfolding Hoare_def assert_def by simp

lemma normal_bind:
  assumes first: "Hoare_nrm P c Q" and second: "\<And>a. Hoare_nrm (Q a) (f a) R"
  shows "Hoare_nrm P (MonadErr.bind c f) R"
  apply (hoare_nrm_bind first)
  by (rule second)

lemma normal_unit_bind:
  fixes c :: "('s,unit) MonadErrBasic.program"
  assumes first: "Hoare_nrm P c (\<lambda>_. Q)" and second: "Hoare_nrm Q d R"
  shows "Hoare_nrm P (MonadErr.bind c (\<lambda>_. d)) R"
  apply (hoare_nrm_bind' first)
  by (rule second)

lemma normal_dictionary_bind:
  assumes first: "Hoare_nrm P c Q" and second: "\<And>a. Hoare_nrm (Q a) (f a) R"
  shows "Hoare_nrm P (Monad.bind MonadErrBasic.state_rel_monad c f) R"
  apply (hoare_nrm_bind first)
  by (rule second)

lemma normal_pre:
  assumes H: "Hoare_nrm P c Q" and pre: "\<And>s. P' s \<Longrightarrow> P s"
  shows "Hoare_nrm P' c Q"
  apply (hoare_nrm_cons_pre H)
  by (rule pre)

lemma normal_post:
  assumes H: "Hoare_nrm P c Q" and post: "\<And>a s. Q a s \<Longrightarrow> R a s"
  shows "Hoare_nrm P c R"
  apply (hoare_nrm_cons_post H)
  by (rule post)

lemma normal_consequence:
  assumes H: "Hoare_nrm P c Q" and pre: "\<And>s. P' s \<Longrightarrow> P s"
    and post: "\<And>a s. Q a s \<Longrightarrow> R a s"
  shows "Hoare_nrm P' c R"
  apply (hoare_nrm_cons H)
  subgoal by (rule pre)
  subgoal by (rule post)
  done

lemma normal_existential:
  assumes H: "\<And>x. Hoare_nrm (P x) c Q"
  shows "Hoare_nrm (\<lambda>s. \<exists>x. P x s) c Q"
  apply hoare_nrm_intros
  by (rule H)

lemma normal_stateless:
  assumes H: "B \<Longrightarrow> Hoare_nrm P c Q"
  shows "Hoare_nrm (\<lambda>s. P s \<and> B) c Q"
  apply stateless_nrm_intros
  apply (rule H)
  by assumption

lemma normal_equivalence:
  "ProgramPO.equiv (MonadErr.bind (MonadErr.ret x) f) (f x)"
  by monad_nrm_equiv

lemma supplied_equivalent_specification:
  assumes H: "Hoare_nrm P c Q"
  shows "Hoare_nrm P (MonadErr.bind (MonadErr.ret ()) (\<lambda>_.c)) Q"
  by (hoare_nrm_apply H)

lemma conjunction_order:
  assumes A: "Hoare_nrm P c A" and B: "Hoare_nrm P c B"
  shows "Hoare_nrm P c (\<lambda>a s. A a s \<and> B a s)"
  apply hoare_nrm_conj
  apply assumption
  apply (rule A)
  apply assumption
  by (rule B)

ML \<open>
val ctxt = Proof_Context.init_global @{theory};
val goal = Syntax.read_prop ctxt
  "Hoare_nrm (P::'s=>bool) (c::('s,'r) MonadErrBasic.program) (%a s. (A::'r=>'s=>bool) a s & B a s)";
val state = Goal.init (Thm.cterm_of ctxt goal);
val result = Seq.hd (NO_CONTEXT_TACTIC ctxt
  (Method.method_cmd ctxt (Token.make_src (@{method hoare_nrm_conj}, Position.none) []) ctxt []) state);
fun is_hoare proposition =
  (case strip_comb (HOLogic.dest_Trueprop (Logic.strip_assums_concl proposition)) of
    (Const (name,_),_) => name = @{const_name Hoare_nrm} | _ => false)
  handle TERM _ => false;
val _ = if map is_hoare (Thm.prems_of result) = [false,true,false,true] then ()
  else error "Normal conjunction must retain ordered consequence/left/consequence/right obligations";
\<close>

lemma wrong_rule_rejected:
  assumes first: "Hoare_nrm P c Q" and wrong: True and second: "\<And>a. Hoare_nrm (Q a) (f a) R"
  shows "Hoare_nrm P (MonadErr.bind c f) R"
  apply (fails \<open>hoare_nrm_bind wrong\<close>)
  apply (hoare_nrm_bind first)
  by (rule second)

end
