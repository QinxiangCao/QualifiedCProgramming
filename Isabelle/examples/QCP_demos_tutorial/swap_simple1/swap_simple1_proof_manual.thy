theory swap_simple1_proof_manual
  imports swap_simple1_goal swap_simple1_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: swap_simple1_goal.swap_simple1_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_swap_int_pair_entail_wit_1_split_goal_spatial: "vc.swap_int_pair_entail_wit_1_split_goal_spatial"
  by (simp add: swap_simple1_lib.QCP32BE_Operations.store_int_pair_def
    DerivedNamesSig.derivable1_def)

lemma proof_of_swap_int_pair_return_wit_1_split_goal_spatial: "vc.swap_int_pair_return_wit_1_split_goal_spatial"
  by (simp add: swap_simple1_lib.QCP32BE_Operations.store_int_pair_def
    DerivedNamesSig.derivable1_def)

lemma proof_of_swap_int_pair_entail_wit_1 [swap_simple1_goal_vc_proofs]: "vc.swap_int_pair_entail_wit_1"
  by (rule disjI2, rule proof_of_swap_int_pair_entail_wit_1_split_goal_spatial)

lemma proof_of_swap_int_pair_return_wit_1 [swap_simple1_goal_vc_proofs]: "vc.swap_int_pair_return_wit_1"
  by (rule disjI2, rule proof_of_swap_int_pair_return_wit_1_split_goal_spatial)

end

end
