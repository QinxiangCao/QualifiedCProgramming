From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_c_program.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_goal.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_proof_auto.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_proof_lib.
Local Open Scope sac.

Lemma proof_of_ht_add_entail_wit_1_split_goal_1 : ht_add_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_ht_add_entail_wit_1_split_goal_2 : ht_add_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_ht_add_entail_wit_1 : ht_add_entail_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  subst.
  pose proof (Z.rem_bound_pos (key_hash k) (Zlength ptrs) ltac:(lia) ltac:(lia)) as Hindex.
  entailer_with ltac:(lia).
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
  entailer_with ltac:(idtac).
Qed.

Lemma proof_of_ht_add_entail_wit_5 : ht_add_entail_wit_5.
Proof.
  LLM_pre_process ltac:(auto).
  subst.
  Exists (l1 ++ [(cur_k, cur_v)]).
  Exists rest_tail.
  entailer_with ltac:(idtac).
  - rewrite derivable1_andp_elim2.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth ((key_hash k) % (Zlength ptrs)) ptrs 0)
      node cur_next cur_key cur_val cur_k cur_v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc;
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
  Exists key_hash hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  entailer_with ltac:(idtac).
  - rewrite <- PreH13.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc; try lia; try cancel.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try cancel.
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try cancel.
    rewrite replace_Znth_Znth.
    clear -PreH8.
    unfold entails_emp in PreH8.
    sep_apply (PreH8 cur_key cur_k). entailer_with ltac:(idtac).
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
  entailer_with ltac:(tauto).
Qed.

Lemma proof_of_ht_add_return_wit_3 : ht_add_return_wit_3.
Proof.
  LLM_pre_process ltac:(auto).
  do 3 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists key_hash hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  entailer_with ltac:(idtac).
  - rewrite <- PreH12.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc; try lia; try cancel.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try cancel.
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try cancel.
    rewrite replace_Znth_Znth.
    clear -PreH7.
    unfold entails_emp in PreH7.
    sep_apply (PreH7 cur_key cur_k). entailer_with ltac:(idtac).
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
  Exists key_hash hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  entailer_with ltac:(idtac).
  - rewrite <- PreH13.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc; try lia; try cancel.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try lia; try cancel.
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try lia; try cancel.
    rewrite replace_Znth_Znth.
    entailer_with ltac:(idtac).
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
  Exists key_hash hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  entailer_with ltac:(idtac);
    repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
  - rewrite <- PreH12.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc; try (dump_pre_spatial; lia).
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
    sep_apply (PreH3 cur_val cur_v). entailer_with ltac:(idtac).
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
  Exists key_hash hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  entailer_with ltac:(idtac);
    repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
  - rewrite <- PreH11.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc; try (dump_pre_spatial; lia).
    2: lia.
    unfold ht_chain.
    sep_apply (ht_chain_seg_app storeK storeV
      (Znth index ptrs 0) cur_next 0 (l1 +:: (k, v)) rest_tail); try (dump_pre_spatial; lia).
    rewrite <- app_assoc. simpl.
    fold (ht_chain storeK storeV
      (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)).
    sep_apply (ht_bucket_chains_merge_replace_Znth storeK storeV
      index ptrs buckets (Znth index ptrs 0) (l1 ++ (k, v) :: rest_tail)); try (dump_pre_spatial; lia).
    2-3: lia.
    rewrite replace_Znth_Znth.
    unfold entails_emp in PreH3, PreH6.
    sep_apply (PreH3 cur_val cur_v).
    sep_apply (PreH6 cur_key cur_k).
    entailer_with ltac:(tauto).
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
  Exists key_hash hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  entailer_with ltac:(idtac); repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
  - rewrite <- PreH12.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc; try lia; try (dump_pre_spatial; lia).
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
  Exists key_hash hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  entailer_with ltac:(idtac).
  - rewrite <- PreH13.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc; try lia; try cancel.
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
    sep_apply (PreH4 cur_val cur_v). entailer_with ltac:(idtac).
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
  Exists key_hash hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  entailer_with ltac:(idtac).
  - rewrite <- PreH12.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc; try lia; try cancel.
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
    sep_apply (PreH7 cur_key cur_k). entailer_with ltac:(idtac).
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
  entailer_with ltac:(tauto).
Qed.

Lemma proof_of_ht_add_return_wit_16 : ht_add_return_wit_16.
Proof.
  LLM_pre_process ltac:(auto).
  do 2 rewrite derivable1_andp_elim2.
  destruct (map_insert_exists key_eq k v m) as [new_m Hinsert].
  Exists new_m.
  unfold ht_store_map, ht_store.
  Exists key_hash hash equal key_free value_free cap bucks
    (replace_Znth index (l1 ++ (k, v) :: rest_tail) buckets).
  Exists (replace_Znth index (Znth index ptrs 0) ptrs).
  entailer_with ltac:(idtac).
  - rewrite <- PreH13.
    pose proof (ht_chain_seg_snoc storeK storeV
      (Znth index ptrs 0) node cur_next key val k v l1) as Hsnoc.
    repeat rewrite eval_addr_expr_spec in Hsnoc.
    repeat rewrite eval_addr_expr_spec.
    cbn in Hsnoc |- *.
    sep_apply Hsnoc; try lia; try cancel.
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
    sep_apply (PreH8 cur_key cur_k). entailer_with ltac:(idtac).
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
  rewrite !hash_table_header_field_address.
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
    Exists key_hash hash equal key_free value_free cap bucks
      (replace_Znth index ((k, v) :: l1) buckets).
    Exists (replace_Znth index retval_2 ptrs).
    entailer_with ltac:(idtac).
    + rewrite ht_chain_null_nil_equiv. elim_emp.
      fold (ht_chain storeK storeV (Znth index ptrs 0) l1).
      pose proof (ht_chain_cons storeK storeV retval_2 key val
        (Znth index ptrs 0) k v l1 PreH1) as Hcons.
      simpl eval_addr_expr in Hcons |- *.
      sep_apply_l_atomic Hcons.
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
  entailer_with ltac:(idtac).
Qed.

Lemma proof_of_ht_add_which_implies_wit_1 : ht_add_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ht_add_which_implies_wit_1_split_goal_spatial.
Qed.
