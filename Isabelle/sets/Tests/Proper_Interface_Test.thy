theory Proper_Interface_Test
  imports "./SetElement_Test" SetsClass.SetsClass
begin

lemma global_membership_congruence:
  "Proper (respectful (=) (respectful (\<longleftrightarrow>) (\<longleftrightarrow>)))
    (In direct_element)"
  by (rule Prop_SETS_Properties.Sets_In_congr, rule distinct_membership_instances(1))

lemma local_pair_is_not_a_global_contract:
  "(True \<longleftrightarrow> ((True \<longrightarrow> True) \<and> (True \<longrightarrow> True))) \<and>
    \<not> Proper (respectful (\<lambda>(_::bool) _. True) (\<longleftrightarrow>)) id"
  unfolding Proper_def respectful_def by auto

lemma inclusion_dictionaries_cannot_be_swapped:
  "\<not> Proper (respectful (=) (respectful (\<longrightarrow>) (\<longrightarrow>))) (In inverse_element)"
  unfolding Proper_def respectful_def inverse_element_def by auto

ML \<open>
val contracts = @{thms In_aux_mono Sets_In_mono SETS_Properties.Sets_In_congr
  SETS_PROD_Distr.Sets_liftL_mono SETS_PROD_Distr.Sets_liftR_mono
  SETS_PROD_Distr.Sets_liftL_congr SETS_PROD_Distr.Sets_liftR_congr
  SETS_PROD_Distr.Sets_prod_mono SETS_PROD_Distr.Sets_prod_congr
  PRE_RELS_Properties.Rels_concat_mono_aux PRE_RELS_Properties.Rels_concat_mono_aux'
  PRE_RELS_Properties.Rels_concat_congr_aux RELS_Properties.Rels_concat_mono
  RELS_Properties.Rels_concat_congr Derived_RELS_TestSpec_Context.Rels_test_congr};
val _ = List.app (fn th =>
  (case HOLogic.dest_Trueprop (Logic.strip_assums_concl (Thm.prop_of th)) of
    Const (n, _) $ _ $ _ => if n = @{const_name Proper} then ()
      else error "Expected a source-shaped Proper conclusion"
  | _ => error "Missing Proper conclusion")) contracts;
val _ = if null (Thm_Deps.all_oracles contracts) then () else error "Proper field oracle";
\<close>

end
