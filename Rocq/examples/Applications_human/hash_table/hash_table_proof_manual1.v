From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_def.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_goal.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_proof_auto.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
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
  asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
  unfold ht_specs, ht_hash_spec.
  rewrite !derivable1_andp_elim1.
  apply func_ptr_spec_mono. clear.
  intros.
  Intros_r k. Exists_l k.
  apply HoareFun_conseq.
  - intros. reflexivity.
  - simpl. intros. asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
Qed.

Lemma proof_of_ht_specs_get_equal_spec_return_wit_1 : ht_specs_get_equal_spec_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
  unfold ht_specs, ht_equal_spec.
  do 2 rewrite derivable1_andp_elim1.
  rewrite derivable1_andp_elim2.
  apply func_ptr_spec_mono. clear.
  intros.
  Intros_r a b. Exists_l a b.
  apply HoareFun_conseq.
  - intros. reflexivity.
  - simpl. intros (x, y) r. unfold derivable1, andp, orp. tauto.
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
  - Left. asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
  - Right. rewrite func_ptr_spec_nonzero'. asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
    apply func_ptr_spec_mono. clear.
    intros. Intros_r k. Exists_l k.
    apply HoareFun_conseq; simpl; intros; asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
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
  - Left. asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
  - Right. rewrite func_ptr_spec_nonzero'. asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
    apply func_ptr_spec_mono. clear.
    intros. Intros_r k. Exists_l k.
    apply HoareFun_conseq; simpl; intros; asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
Qed.

Lemma proof_of_ht_store_map_unfold_return_wit_1 : ht_store_map_unfold_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  unfold ht_store_map, ht_store.
  Intros hash equal key_free value_free cap bucks buckets ptrs.
  Exists hash equal key_free value_free cap bucks ptrs buckets.
  asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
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
  asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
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
  Exists hash equal key_free value_free.
  Exists capacity retval.
  Exists (repeat_Z (@nil (K * V)) capacity).
  unfold ht_store.
  Exists (zeros capacity).
  assert (Zlength (repeat_Z (@nil (K * V)) capacity) = capacity) as Hlen.
  { unfold repeat_Z. rewrite Zlength_correct, repeat_length. lia. }
  assert (Zlength (zeros capacity) = capacity) as Hlen2.
  { unfold zeros. rewrite Zlength_correct, repeat_length. lia. }
  unfold ht_specs.
  asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
  - rewrite (ht_bucket_chains_zeros_repeat_nil storeK storeV capacity).
    asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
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
       PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7)).
Qed.

Lemma proof_of_ht_add_entail_wit_1_split_goal_1 : ht_add_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_ht_add_entail_wit_1_split_goal_2 : ht_add_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_ht_add_entail_wit_1 : ht_add_entail_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  subst.
  pose proof (Z.rem_bound_pos (key_hash k) (Zlength ptrs) ltac:(lia) ltac:(lia)) as Hindex.
  asrt_simpl; andp_cancel; simpl_entail; try lia.
Qed.

Lemma proof_of_ht_add_entail_wit_2_split_goal_1 : ht_add_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_ht_add_entail_wit_2_split_goal_2 : ht_add_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_ht_add_entail_wit_2 : ht_add_entail_wit_2.
Proof.
  LLM_pre_process ltac:(auto).
  subst.
  Exists nil.
  Exists (Znth (Z.rem (key_hash k) (Zlength ptrs)) buckets inhabitant).
  asrt_simpl; sepcon_assoc_change; andp_cancel; simpl_entail.
Qed.

Lemma proof_of_ht_add_entail_wit_5 : ht_add_entail_wit_5.
Proof.
  LLM_pre_process ltac:(auto).
  subst.
  Exists (l1 ++ [(cur_k, cur_v)]).
  Exists rest_tail.
  asrt_simpl; andp_cancel; simpl_entail.
  - rewrite derivable1_andp_elim2.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth ((key_hash k) % (Zlength ptrs)) ptrs 0)
      node cur_next cur_key cur_val cur_k cur_v l1);
      try lia; try cancel.
  - intros pk pv Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    + exact (PreH8 pk pv Hin).
    + simpl in Hin. destruct Hin as [Heq | []].
      injection Heq; intros; subst; exact PreH1.
  - rewrite <- PreH6.
    rewrite <- (app_assoc l1 ((cur_k, cur_v) :: nil) rest_tail). reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_1 : ht_add_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  do 3 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  asrt_simpl; andp_cancel; simpl_entail.
  - rewrite <- PreH13.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1); try lia; try cancel.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try cancel.
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try cancel.
    rewrite replace_Znth_Znth.
    cancel. clear -PreH8.
    unfold entails_emp in PreH8.
    sep_apply (PreH8 cur_key cur_k). asrt_simpl; cancel.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Z.rem_mod_nonneg in PreH13 by lia.
    eapply buckets_abs_replace_first_in_bucket
      with (old_v := cur_v); eauto.
    rewrite (Znth_indep buckets index nil inhabitant)
      by (rewrite PreH24, PreH13; apply Z.mod_pos_bound; lia).
    rewrite <- PreH14, PreH11. reflexivity.
  - rewrite Z.rem_mod_nonneg in PreH13 by lia.
    eapply buckets_hash_replace_entry
      with (old_entry := (cur_k, cur_v)); eauto.
    + rewrite PreH13. apply Z.mod_pos_bound. lia.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH24, PreH13; apply Z.mod_pos_bound; lia).
      rewrite <- PreH14, PreH11. reflexivity.
  - eapply buckets_unique_replace_entry
      with (old_k := cur_k) (old_v := cur_v); eauto.
    + rewrite PreH24, PreH13; split; assumption.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH24, PreH13; split; assumption).
      rewrite <- PreH14, PreH11. reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_2 : ht_add_return_wit_2.
Proof.
  LLM_pre_process ltac:(auto).
  subst cur_key.
  unfold store_exclusive in PreH7.
  do 5 rewrite derivable1_andp_elim2.
  sep_apply (PreH7 key cur_k k).
  asrt_simpl; cancel.
  apply coq_prop_andp_left; intro Hfalse; contradiction.
Qed.

Lemma proof_of_ht_add_return_wit_3 : ht_add_return_wit_3.
Proof.
  LLM_pre_process ltac:(auto).
  do 3 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  asrt_simpl; andp_cancel; simpl_entail.
  - rewrite <- PreH12.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1); try lia; try cancel.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try cancel.
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try cancel.
    rewrite replace_Znth_Znth.
    cancel. clear -PreH7.
    unfold entails_emp in PreH7.
    sep_apply (PreH7 cur_key cur_k). asrt_simpl; cancel.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Z.rem_mod_nonneg in PreH12 by lia.
    eapply buckets_abs_replace_first_in_bucket
      with (old_v := cur_v); eauto.
    rewrite (Znth_indep buckets index nil inhabitant)
      by (rewrite PreH23, PreH12; apply Z.mod_pos_bound; lia).
    rewrite <- PreH13, PreH10. reflexivity.
  - rewrite Z.rem_mod_nonneg in PreH12 by lia.
    eapply buckets_hash_replace_entry
      with (old_entry := (cur_k, cur_v)); eauto.
    + rewrite PreH12. apply Z.mod_pos_bound. lia.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH23, PreH12; apply Z.mod_pos_bound; lia).
      rewrite <- PreH13, PreH10. reflexivity.
  - eapply buckets_unique_replace_entry
      with (old_k := cur_k) (old_v := cur_v); eauto.
    + rewrite PreH23, PreH12; split; assumption.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH23, PreH12; split; assumption).
      rewrite <- PreH13, PreH10. reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_4 : ht_add_return_wit_4.
Proof.
  LLM_pre_process ltac:(auto).
  do 4 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  asrt_simpl; andp_cancel; simpl_entail.
  - rewrite <- PreH13.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1); try lia; try cancel.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try cancel.
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try cancel.
    rewrite replace_Znth_Znth.
    asrt_simpl; cancel.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Z.rem_mod_nonneg in PreH13 by lia.
    eapply buckets_abs_replace_first_in_bucket
      with (old_v := cur_v); eauto.
    rewrite (Znth_indep buckets index nil inhabitant)
      by (rewrite PreH24, PreH13; apply Z.mod_pos_bound; lia).
    rewrite <- PreH14, PreH11. reflexivity.
  - rewrite Z.rem_mod_nonneg in PreH13 by lia.
    eapply buckets_hash_replace_entry
      with (old_entry := (cur_k, cur_v)); eauto.
    + rewrite PreH13. apply Z.mod_pos_bound. lia.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH24, PreH13; apply Z.mod_pos_bound; lia).
      rewrite <- PreH14, PreH11. reflexivity.
  - eapply buckets_unique_replace_entry
      with (old_k := cur_k) (old_v := cur_v); eauto.
    + rewrite PreH24, PreH13; split; assumption.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH24, PreH13; split; assumption).
      rewrite <- PreH14, PreH11. reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_5 : ht_add_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  do 3 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  asrt_simpl; sepcon_assoc_change; andp_cancel;
    repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
  - rewrite <- PreH12.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1); try (dump_pre_spatial; lia).
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try (dump_pre_spatial; lia).
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try (dump_pre_spatial; lia).
    rewrite replace_Znth_Znth.
    unfold entails_emp in PreH3.
    sep_apply (PreH3 cur_val cur_v). asrt_simpl; cancel.
    all: try lia; try (rewrite PreH22, PreH12; lia).
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Z.rem_mod_nonneg in PreH12 by lia.
    eapply buckets_abs_replace_first_in_bucket
      with (old_v := cur_v); eauto.
    rewrite (Znth_indep buckets index nil inhabitant)
      by (rewrite PreH23, PreH12; apply Z.mod_pos_bound; lia).
    rewrite <- PreH13, PreH10. reflexivity.
  - rewrite Z.rem_mod_nonneg in PreH12 by lia.
    eapply buckets_hash_replace_entry
      with (old_entry := (cur_k, cur_v)); eauto.
    + rewrite PreH12. apply Z.mod_pos_bound. lia.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH23, PreH12; apply Z.mod_pos_bound; lia).
      rewrite <- PreH13, PreH10. reflexivity.
  - eapply buckets_unique_replace_entry
      with (old_k := cur_k) (old_v := cur_v); eauto.
    + rewrite PreH23, PreH12; split; assumption.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH23, PreH12; split; assumption).
      rewrite <- PreH13, PreH10. reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_6 : ht_add_return_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst cur_val.
  unfold store_exclusive in PreH3.
  do 5 rewrite derivable1_andp_elim2.
  sep_apply (PreH3 val cur_v v).
  Intros_p Hfalse. contradiction.
Qed.

Lemma proof_of_ht_add_return_wit_7 : ht_add_return_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  do 2 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  asrt_simpl; sepcon_assoc_change; andp_cancel;
    repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
  - rewrite <- PreH11.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1); try (dump_pre_spatial; lia).
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try (dump_pre_spatial; lia).
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try (dump_pre_spatial; lia).
    rewrite replace_Znth_Znth.
    unfold entails_emp in PreH3, PreH6.
    sep_apply (PreH3 cur_val cur_v).
    sep_apply (PreH6 cur_key cur_k). asrt_simpl; cancel.
    all: try lia; try (rewrite PreH21, PreH11; lia).
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Z.rem_mod_nonneg in PreH11 by lia.
    eapply buckets_abs_replace_first_in_bucket
      with (old_v := cur_v); eauto.
    rewrite (Znth_indep buckets index nil inhabitant)
      by (rewrite PreH22, PreH11; apply Z.mod_pos_bound; lia).
    rewrite <- PreH12, PreH9. reflexivity.
  - rewrite Z.rem_mod_nonneg in PreH11 by lia.
    eapply buckets_hash_replace_entry
      with (old_entry := (cur_k, cur_v)); eauto.
    + rewrite PreH11. apply Z.mod_pos_bound. lia.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH22, PreH11; apply Z.mod_pos_bound; lia).
      rewrite <- PreH12, PreH9. reflexivity.
  - eapply buckets_unique_replace_entry
      with (old_k := cur_k) (old_v := cur_v); eauto.
    + rewrite PreH22, PreH11; split; assumption.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH22, PreH11; split; assumption).
      rewrite <- PreH12, PreH9. reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_8 : ht_add_return_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst cur_val.
  unfold store_exclusive in PreH3.
  do 4 rewrite derivable1_andp_elim2.
  sep_apply (PreH3 val cur_v v).
  Intros_p Hfalse. contradiction.
Qed.

Lemma proof_of_ht_add_return_wit_9 : ht_add_return_wit_9.
Proof.
  LLM_pre_process ltac:(auto).
  subst cur_key.
  unfold store_exclusive in PreH6.
  do 4 rewrite derivable1_andp_elim2.
  sep_apply (PreH6 key cur_k k).
  Intros_p Hfalse. contradiction.
Qed.

Lemma proof_of_ht_add_return_wit_10 : ht_add_return_wit_10.
Proof.
  LLM_pre_process ltac:(auto).
  subst cur_key.
  unfold store_exclusive in PreH6.
  do 5 rewrite derivable1_andp_elim2.
  sep_apply (PreH6 key cur_k k).
  Intros_p Hfalse. contradiction.
Qed.

Lemma proof_of_ht_add_return_wit_11 : ht_add_return_wit_11.
Proof.
  LLM_pre_process ltac:(auto).
  do 2 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  andp_cancel; repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
  - rewrite <- PreH12.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1); try lia; try (dump_pre_spatial; lia).
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try (dump_pre_spatial; lia).
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try (dump_pre_spatial; lia).
    rewrite replace_Znth_Znth.
    unfold entails_emp in PreH3, PreH7.
    sep_apply (PreH3 cur_val cur_v).
    sep_apply (PreH7 cur_key cur_k). cancel. elim_emp; reflexivity.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Z.rem_mod_nonneg in PreH12 by lia.
    eapply buckets_abs_replace_first_in_bucket
      with (old_v := cur_v); eauto.
    rewrite (Znth_indep buckets index nil inhabitant)
      by (rewrite PreH23, PreH12; apply Z.mod_pos_bound; lia).
    rewrite <- PreH13, PreH10. reflexivity.
  - rewrite Z.rem_mod_nonneg in PreH12 by lia.
    eapply buckets_hash_replace_entry
      with (old_entry := (cur_k, cur_v)); eauto.
    + rewrite PreH12. apply Z.mod_pos_bound. lia.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH23, PreH12; apply Z.mod_pos_bound; lia).
      rewrite <- PreH13, PreH10. reflexivity.
  - eapply buckets_unique_replace_entry
      with (old_k := cur_k) (old_v := cur_v); eauto.
    + rewrite PreH23, PreH12; split; assumption.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH23, PreH12; split; assumption).
      rewrite <- PreH13, PreH10. reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_12 : ht_add_return_wit_12.
Proof.
  LLM_pre_process ltac:(auto).
  subst cur_val.
  unfold store_exclusive in PreH3.
  do 4 rewrite derivable1_andp_elim2.
  sep_apply (PreH3 val cur_v v).
  Intros_p Hfalse. contradiction.
Qed.

Lemma proof_of_ht_add_return_wit_13 : ht_add_return_wit_13.
Proof.
  LLM_pre_process ltac:(auto).
  do 3 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  asrt_simpl; andp_cancel; simpl_entail.
  - rewrite <- PreH13.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1); try lia; try cancel.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try cancel.
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try cancel.
    rewrite replace_Znth_Znth.
    unfold entails_emp in PreH4.
    sep_apply (PreH4 cur_val cur_v). asrt_simpl; andp_cancel; simpl_entail; try lia; try cancel.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Z.rem_mod_nonneg in PreH13 by lia.
    eapply buckets_abs_replace_first_in_bucket
      with (old_v := cur_v); eauto.
    rewrite (Znth_indep buckets index nil inhabitant)
      by (rewrite PreH24, PreH13; apply Z.mod_pos_bound; lia).
    rewrite <- PreH14, PreH11. reflexivity.
  - rewrite Z.rem_mod_nonneg in PreH13 by lia.
    eapply buckets_hash_replace_entry
      with (old_entry := (cur_k, cur_v)); eauto.
    + rewrite PreH13. apply Z.mod_pos_bound. lia.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH24, PreH13; apply Z.mod_pos_bound; lia).
      rewrite <- PreH14, PreH11. reflexivity.
  - eapply buckets_unique_replace_entry
      with (old_k := cur_k) (old_v := cur_v); eauto.
    + rewrite PreH24, PreH13; split; assumption.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH24, PreH13; split; assumption).
      rewrite <- PreH14, PreH11. reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_14 : ht_add_return_wit_14.
Proof.
  LLM_pre_process ltac:(auto).
  do 2 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  asrt_simpl; andp_cancel; simpl_entail.
  - rewrite <- PreH12.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1); try lia; try cancel.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try cancel.
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try cancel.
    rewrite replace_Znth_Znth.
    unfold entails_emp in PreH4, PreH7.
    sep_apply (PreH4 cur_val cur_v).
    sep_apply (PreH7 cur_key cur_k). asrt_simpl; andp_cancel; simpl_entail; try lia; try cancel.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Z.rem_mod_nonneg in PreH12 by lia.
    eapply buckets_abs_replace_first_in_bucket
      with (old_v := cur_v); eauto.
    rewrite (Znth_indep buckets index nil inhabitant)
      by (rewrite PreH23, PreH12; apply Z.mod_pos_bound; lia).
    rewrite <- PreH13, PreH10. reflexivity.
  - rewrite Z.rem_mod_nonneg in PreH12 by lia.
    eapply buckets_hash_replace_entry
      with (old_entry := (cur_k, cur_v)); eauto.
    + rewrite PreH12. apply Z.mod_pos_bound. lia.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH23, PreH12; apply Z.mod_pos_bound; lia).
      rewrite <- PreH13, PreH10. reflexivity.
  - eapply buckets_unique_replace_entry
      with (old_k := cur_k) (old_v := cur_v); eauto.
    + rewrite PreH23, PreH12; split; assumption.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH23, PreH12; split; assumption).
      rewrite <- PreH13, PreH10. reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_15 : ht_add_return_wit_15.
Proof.
  LLM_pre_process ltac:(auto).
  subst cur_key.
  unfold store_exclusive in PreH7.
  do 4 rewrite derivable1_andp_elim2.
  sep_apply (PreH7 key cur_k k).
  asrt_simpl; andp_cancel; simpl_entail; try lia; try cancel.
Qed.

Lemma proof_of_ht_add_return_wit_16 : ht_add_return_wit_16.
Proof.
  LLM_pre_process ltac:(auto).
  do 2 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  asrt_simpl; andp_cancel; simpl_entail.
  - rewrite <- PreH13.
    sep_apply (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1); try lia; try cancel.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try cancel.
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try cancel.
    rewrite replace_Znth_Znth.
    unfold entails_emp in PreH4, PreH8.
    sep_apply (PreH4 cur_val cur_v).
    sep_apply (PreH8 cur_key cur_k). asrt_simpl; andp_cancel; simpl_entail; try lia; try cancel.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Zlength_replace_Znth. auto.
  - rewrite Z.rem_mod_nonneg in PreH13 by lia.
    eapply buckets_abs_replace_first_in_bucket
      with (old_v := cur_v); eauto.
    rewrite (Znth_indep buckets index nil inhabitant)
      by (rewrite PreH24, PreH13; apply Z.mod_pos_bound; lia).
    rewrite <- PreH14, PreH11. reflexivity.
  - rewrite Z.rem_mod_nonneg in PreH13 by lia.
    eapply buckets_hash_replace_entry
      with (old_entry := (cur_k, cur_v)); eauto.
    + rewrite PreH13. apply Z.mod_pos_bound. lia.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH24, PreH13; apply Z.mod_pos_bound; lia).
      rewrite <- PreH14, PreH11. reflexivity.
  - eapply buckets_unique_replace_entry
      with (old_k := cur_k) (old_v := cur_v); eauto.
    + rewrite PreH24, PreH13; split; assumption.
    + rewrite (Znth_indep buckets index nil inhabitant)
        by (rewrite PreH24, PreH13; split; assumption).
      rewrite <- PreH14, PreH11. reflexivity.
Qed.

Lemma proof_of_ht_add_return_wit_17 : ht_add_return_wit_17.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite derivable1_andp_elim2.
  subst node.
  destruct l2 as [| [lk lv] tail].
  - rewrite app_nil_r in PreH4.
    rewrite (Znth_indep buckets index inhabitant nil)
      in PreH4 by (rewrite PreH14, PreH3; split; assumption).
    assert (Hindex : index = key_hash k mod cap) by
      (rewrite PreH3, Z.rem_mod_nonneg by assumption; reflexivity).
    edestruct (buckets_insert_new_head key_eq key_hash
      cap index buckets l1 m k v)
      as [new_m [Hinsert [Hnew_abs [Hnew_hash Hnew_unique]]]];
      try solve [eauto].
    Exists new_m.
    unfold ht_store_map, ht_store.
    Exists hash equal key_free value_free cap bucks
      (replace_Znth index ((k, v) :: l1) buckets).
    Exists (replace_Znth index retval_2 ptrs).
    asrt_simpl; andp_cancel; simpl_entail.
    + rewrite ht_chain_null_nil_equiv. elim_emp.
      fold (ht_chain storeK storeV (Znth index ptrs 0) l1).
      sep_apply (ht_chain_cons storeK storeV retval_2 key val
        (Znth index ptrs 0) k v l1 PreH1).
      rewrite <- PreH3.
      sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
        index ptrs buckets retval_2 ((k, v) :: l1)); try lia; try cancel.
    + rewrite Zlength_replace_Znth; auto.
    + rewrite Zlength_replace_Znth; auto.
  - unfold ht_chain; simpl.
    andp_lift (“ 0 <> 0 ”); apply coq_prop_andp_left; intros; lia.
Qed.

Lemma proof_of_ht_add_which_implies_wit_1_split_goal_spatial : ht_add_which_implies_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(auto).
  cbn [ht_chain_seg].
  asrt_simpl; andp_cancel; simpl_entail.
Qed.

Lemma proof_of_ht_add_which_implies_wit_1 : ht_add_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ht_add_which_implies_wit_1_split_goal_spatial.
Qed.
