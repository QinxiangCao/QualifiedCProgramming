theory Selected_ConAssertion_Full_Test imports Selected_ConAssertion_Carrier_Test begin
interpretation ordinary_CSL: CSL ordinary_S id id id id
  unfolding ordinary_S_def
  by unfold_locales (auto simp: STS_Operations.dictionary_wf_def Carrier_Set_Operations.rep_empty_def)

lemma naive_signature:
  "SeparationLogicSig naive_CSL.join naive_CSL.is_unit naive_CSL.mstore naive_CSL.mstore_noninit"
  by (rule naive_CSL.signature.SeparationLogicSig_axioms)
lemma ordinary_signature:
  "SeparationLogicSig ordinary_CSL.join ordinary_CSL.is_unit ordinary_CSL.mstore ordinary_CSL.mstore_noninit"
  by (rule ordinary_CSL.signature.SeparationLogicSig_axioms)
lemma naive_empty_states_is_emp:
  "naive_CSL.at_states () = naive_CSL.emp"
  by (auto simp: naive_CSL.at_states_def DerivedNamesSig.emp_def naive_CSL.is_unit_def
      naive.state_empty_def naive.Tokens.rep_empty_def naive.States.rep_full_def
      mem_empty_def empty_mem_def fun_eq_iff)
lemma naive_tokens_is_emp:
  "naive_CSL.has_tokens () = naive_CSL.emp"
  by (auto simp: naive_CSL.has_tokens_def DerivedNamesSig.emp_def naive_CSL.is_unit_def
      naive.state_empty_def naive.Tokens.rep_empty_def naive.States.rep_full_def
      naive.States.rep_empty_def mem_empty_def empty_mem_def fun_eq_iff)
lemma naive_store_is_memory_store:
  "x \<in> naive_CSL.mstore p v \<longleftrightarrow> (\<exists>w. Byte.eqm v w \<and> s_mem x = single_byte_mem p w)"
  by (simp add: naive_CSL.mstore_def naive.Tokens.rep_empty_def naive.States.rep_full_def)

lemma normalization_preserves_legal_transition:
  "fst a \<in> STS_state S \<Longrightarrow> fst b \<in> STS_state S \<Longrightarrow>
   Transition (qcp_normalize_STS S e) a b = Transition S a b"
  by (simp add: qcp_normalize_STS_def)
lemma normalization_preserves_legal_owned:
  "s \<in> STS_state S \<Longrightarrow> InvownedToken (qcp_normalize_STS S e) s = InvownedToken S s"
  by (simp add: qcp_normalize_STS_def)
lemma normalized_dictionary:
  "STS_Operations.dictionary_wf (qcp_normalize_STS S (te {})) te"
  by (auto simp: STS_Operations.dictionary_wf_def qcp_normalize_STS_def Carrier_Set_Operations.rep_empty_def)

lemma unnormalized_empty_dictionary_rejected:
  "\<not> STS_Operations.dictionary_wf
    (\<lparr>token={}::unit set, STS_state={}::unit set,
      Transition=(\<lambda>_ _. True), InvownedToken=(\<lambda>_. ())\<rparr>) (\<lambda>_. ())"
  by (simp add: STS_Operations.dictionary_wf_def)
lemma source_dictionary_guard:
  "STS_def S td te sd se \<Longrightarrow> STS_Operations.dictionary_wf S te"
  by (rule STS_def.dictionary_valid)

definition proper_S :: "(bool,nat,bool) STS" where
  "proper_S = qcp_normalize_STS
    \<lparr>token={False}, STS_state={0}, Transition=(\<lambda>_ _. True), InvownedToken=(\<lambda>_. False)\<rparr> False"
interpretation proper_CSL: CSL proper_S
  "\<lambda>b. if b then {False} else {}" "\<lambda>X. False \<in> X"
  "\<lambda>b. if b then {0} else {}" "\<lambda>X. 0 \<in> X"
  unfolding proper_S_def
  by unfold_locales
    (auto simp: qcp_normalize_STS_def STS_Operations.dictionary_wf_def
       Carrier_Set_Operations.rep_empty_def split: if_splits)
lemma proper_state_domain:
  "Transition proper_S (s,t) (s',t') \<longleftrightarrow> s=0 \<and> s'=0"
  by (simp add: proper_S_def qcp_normalize_STS_def)
lemma proper_full_state:
  "proper_CSL.States.rep_full = True"
  by (simp add: Carrier_Set_Operations.rep_full_def proper_S_def qcp_normalize_STS_def)
lemma proper_signature:
  "SeparationLogicSig proper_CSL.join proper_CSL.is_unit proper_CSL.mstore proper_CSL.mstore_noninit"
  by (rule proper_CSL.signature.SeparationLogicSig_axioms)


end
