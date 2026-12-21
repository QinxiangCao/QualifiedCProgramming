From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_c_program.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_goal.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_proof_auto.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_proof_lib.
Local Open Scope sac.

Lemma proof_of_entails_emp_unfold_return_wit_1_split_goal_spatial : entails_emp_unfold_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(auto).
Qed.

Lemma proof_of_entails_emp_unfold_return_wit_1 : entails_emp_unfold_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_entails_emp_unfold_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_ht_specs_get_hash_spec_return_wit_1 : ht_specs_get_hash_spec_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  entailer_with ltac:(idtac).
  unfold ht_specs, ht_hash_spec.
  derive_func_ptr_spec.
  Intros_r k. Exists_l k.
  apply HoareFun_conseq.
  - intros. reflexivity.
  - simpl. intros. entailer_with ltac:(lia).
Qed.

Lemma proof_of_ht_specs_get_equal_spec_return_wit_1 : ht_specs_get_equal_spec_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  entailer_with ltac:(idtac).
  unfold ht_specs, ht_equal_spec.
  derive_func_ptr_spec.
  Intros_r a b. Exists_l a b.
  apply HoareFun_conseq.
  - intros. reflexivity.
  - simpl. intros (x, y) r.
    unfold derivable1, andp, orp. tauto.
Qed.

Lemma proof_of_ht_specs_get_key_free_spec_return_wit_1 : ht_specs_get_key_free_spec_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  unfold ht_specs, ht_free_spec.
  rewrite (derivable1_andp_elim2 (ht_hash_spec _ _ _)).
  rewrite (derivable1_andp_elim2 (ht_equal_spec _ _ _)).
  rewrite (derivable1_andp_elim1 (_ || _)).
  simpl.
  rewrite logic_equiv_andp_orp_distr_r.
  Split.
  - Left. entailer_with ltac:(tauto).
  - Right. rewrite func_ptr_spec_nonzero'. entailer_with ltac:(idtac).
    derive_func_ptr_spec.
    Intros_r k. Exists_l k.
    apply HoareFun_conseq; simpl; intros; entailer_with ltac:(idtac).
Qed.

Lemma proof_of_ht_specs_get_value_free_spec_return_wit_1 : ht_specs_get_value_free_spec_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  unfold ht_specs, ht_free_spec.
  rewrite (derivable1_andp_elim2 (ht_hash_spec _ _ _)).
  rewrite (derivable1_andp_elim2 (ht_equal_spec _ _ _)).
  rewrite (derivable1_andp_elim2 (_ || _)).
  simpl.
  rewrite logic_equiv_andp_orp_distr_r.
  Split.
  - Left. entailer_with ltac:(tauto).
  - Right. rewrite func_ptr_spec_nonzero'. entailer_with ltac:(idtac).
    derive_func_ptr_spec.
    Intros_r k. Exists_l k.
    apply HoareFun_conseq; simpl; intros; entailer_with ltac:(idtac).
Qed.

Lemma proof_of_ht_store_map_unfold_return_wit_1 : ht_store_map_unfold_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  unfold ht_store_map, ht_store.
  Intros key_hash hash equal key_free value_free cap bucks buckets ptrs.
  Exists key_hash hash equal key_free value_free cap bucks ptrs buckets.
  entailer_with ltac:(tauto).
Qed.

Lemma proof_of_ht_bucket_chains_split_Znth_return_wit_1_split_goal_spatial : ht_bucket_chains_split_Znth_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia).
  apply ht_bucket_chains_split_Znth; lia.
Qed.

Lemma proof_of_ht_bucket_chains_split_Znth_return_wit_1 : ht_bucket_chains_split_Znth_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ht_bucket_chains_split_Znth_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_ht_chain_nonnull_unfold_return_wit_1 : ht_chain_nonnull_unfold_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  sep_apply (ht_chain_nonnull_unfold storeK storeV); eauto.
  Intros cur_key cur_val cur_next.
  Intros cur_k cur_v rest_tail.
  Exists cur_key cur_val cur_next cur_k cur_v rest_tail.
  entailer_with ltac:(idtac).
Qed.

Lemma proof_of_ht_int_hash_return_wit_1_split_goal_1 : ht_int_hash_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite (unsigned_last_nbits_eq
             (Z.shiftr (unsigned_last_nbits key 64) 32) 32);
    [reflexivity |].
  pose proof (unsigned_Lastnbits_range key 64 ltac:(lia)) as Hrange.
  unfold Z.shiftr.
  rewrite Z.shiftl_div_pow2; try lia.
  replace (- - (32)) with 32 by lia.
  split.
  - apply Z.div_le_lower_bound; lia.
  - apply Z.div_lt_upper_bound; lia.
Qed.

Lemma proof_of_ht_int_hash_return_wit_1 : ht_int_hash_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ht_int_hash_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_ht_init_return_wit_1_split_goal_spatial : ht_init_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia).
  unfold ht_store_map.
  Exists key_hash hash equal key_free value_free.
  Exists capacity retval.
  Exists (repeat_Z (@nil (K * V)) capacity).
  unfold ht_store.
  Exists (zeros capacity).
  assert (Zlength (repeat_Z (@nil (K * V)) capacity) = capacity) as Hlen.
  { unfold repeat_Z. rewrite Zlength_correct, repeat_length. lia. }
  assert (Zlength (zeros capacity) = capacity) as Hlen2.
  { unfold zeros. rewrite Zlength_correct, repeat_length. lia. }
  unfold ht_specs.
  repeat rewrite eval_addr_expr_spec. cbn.
  entailer_with ltac:(idtac).
  - rewrite (ht_bucket_chains_zeros_repeat_nil storeK storeV capacity).
    entailer_with ltac:(idtac).
  - unfold buckets_abs, repeat_Z.
    induction (Z.to_nat capacity); simpl.
    + unfold map_empty, empty_mapping. reflexivity.
    + exact IHn.
  - unfold buckets_hash, repeat_Z.
    intros idx k v Hidx Hin.
    rewrite Znth_repeat in Hin.
    contradiction.
  - unfold buckets_unique, repeat_Z.
    induction (Z.to_nat capacity); simpl; auto.
Qed.

Lemma proof_of_ht_init_return_wit_1 : ht_init_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply (rotate_heap_premise__resource_init _ _ _ _ _ _
    (@proof_of_ht_init_return_wit_1_split_goal_spatial K V storeK storeV key_eq key_hash
       h capacity hash equal key_free value_free retval
       PreH1 PreH2 PreH3 PreH4 PreH5 PreH6)).
Qed.
