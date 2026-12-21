From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_c_program.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_goal.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_proof_auto.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_lib.
From SimpleC.EE.Applications_human.hash_table Require Import hash_table_proof_lib.
Local Open Scope sac.

Lemma proof_of_ht_find_entail_wit_1_split_goal_1 : ht_find_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_ht_find_entail_wit_1_split_goal_2 : ht_find_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_ht_find_entail_wit_1 : ht_find_entail_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  subst.
  pose proof (Z.rem_bound_pos (key_hash k) (Zlength ptrs) ltac:(lia) ltac:(lia)) as Hindex.
  entailer_with ltac:(lia).
Qed.

Lemma proof_of_ht_find_entail_wit_2_split_goal_1 : ht_find_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_ht_find_entail_wit_2_split_goal_2 : ht_find_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_ht_find_entail_wit_2 : ht_find_entail_wit_2.
Proof.
  LLM_pre_process ltac:(auto).
  subst.
  Exists nil.
  Exists (Znth (Z.rem (key_hash k) (Zlength ptrs)) buckets inhabitant).
  entailer_with ltac:(idtac).
Qed.

Lemma proof_of_ht_find_entail_wit_5 : ht_find_entail_wit_5.
Proof.
  LLM_pre_process ltac:(auto).
  rewrite derivable1_andp_elim2.
  subst.
  Exists (l1 ++ [(cur_k, cur_v)]).
  Exists rest_tail.
  entailer_with ltac:(lia).
  - pose proof (ht_chain_seg_snoc storeK storeV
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
      injection Heq; intros; subst pk pv.
      unfold key_eq_equiv in PreH7.
      destruct PreH7 as [_ Hsym _].
      intro Hkcur. apply PreH1. exact (Hsym _ _ Hkcur).
  - rewrite <- PreH6.
    rewrite <- (app_assoc l1 ((cur_k, cur_v) :: nil) rest_tail).
    reflexivity.
Qed.

Lemma proof_of_ht_find_return_wit_1 : ht_find_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  Right.
  subst node.
  destruct l2 as [| [lk lv] tail].
  2: { unfold ht_chain; simpl.
       andp_lift (“ 0 <> 0 ”); apply coq_prop_andp_left; intros; lia. }
  rewrite app_nil_r in PreH3.
  rewrite (Znth_indep buckets index inhabitant nil)
    in PreH3 by (rewrite PreH13, PreH2; split; assumption).
  unfold ht_store_map, ht_store.
  Exists key_hash hash equal key_free value_free cap bucks buckets ptrs.
  repeat rewrite eval_addr_expr_spec. cbn -[ht_chain].
  entailer_with ltac:(idtac).
  - rewrite PreH2, PreH3.
    rewrite PreH2.
    fold (ht_chain storeK storeV
      (Znth (Z.rem (key_hash k) cap) ptrs 0)
      (Znth (Z.rem (key_hash k) cap) buckets nil)).
    rewrite logic_equiv_corable_andp_sepcon1.
    + apply derivable1_andp_mono.
      * reflexivity.
      * rewrite derivable1_andp_elim2.
        cancel.
        rewrite ht_chain_null_nil_equiv. elim_emp.
        cancel.
        sep_apply (ht_bucket_chains_merge_remove_Znth storeK storeV
          (Z.rem (key_hash k) cap) ptrs buckets
          ltac:(rewrite PreH12; split; assumption)
          ltac:(rewrite PreH12, PreH13; reflexivity)).
        cancel.
    + apply ht_specs_corable.
  - eapply buckets_abs_get_none_at; eauto.
    + rewrite Z.rem_mod_nonneg by assumption; reflexivity.
    + intros pk pv Hin; apply (PreH5 pk pv).
      rewrite PreH3, PreH2; exact Hin.
Qed.

Lemma proof_of_ht_find_return_wit_2 : ht_find_return_wit_2.
Proof.
  LLM_pre_process ltac:(auto).
  Left.
  assert (Hhit : key_eq k cur_k).
  { unfold key_eq_equiv in PreH7.
    destruct PreH7 as [_ Hsym _].
    exact (Hsym _ _ PreH1). }
  rewrite (Znth_indep buckets index inhabitant nil)
    in PreH6 by (rewrite PreH16, PreH5; split; assumption).
  assert (Hindex : index = key_hash k mod cap).
  { rewrite PreH5, Z.rem_mod_nonneg by assumption. reflexivity. }
  assert (Hget : m k = Some cur_v).
  { eapply (buckets_abs_get_some_at key_eq key_hash cap index buckets m
               k cur_k cur_v l1 rest_tail); try eassumption.
    - rewrite PreH5; split; assumption.
    - rewrite PreH3 in PreH6.
      symmetry; exact PreH6. }
  Exists cur_v; entailer_with ltac:(idtac).
  unfold ht_store_map_value_hole, ht_store_value_hole.
  Exists key_hash hash equal key_free value_free cap bucks buckets ptrs.
  simpl eval_addr_expr.
  entailer_with ltac:(idtac).
  unfold ht_bucket_chains_value_hole.
  rewrite <- Hindex, <- PreH6.
  rewrite logic_equiv_corable_andp_sepcon1.
  - apply derivable1_andp_mono.
    + reflexivity.
    + rewrite derivable1_andp_elim2.
      rewrite derivable1_andp_elim2.
      rewrite PreH5.
      unfold ht_chain_value_hole.
      Exists l1 cur_k cur_v rest_tail node cur_key cur_next.
      repeat rewrite eval_addr_expr_spec. cbn -[ht_chain ht_chain_seg].
      entailer_with ltac:(idtac).
      rewrite PreH3; reflexivity.
  - apply ht_specs_corable.
Qed.

Lemma proof_of_ht_find_which_implies_wit_1_split_goal_spatial : ht_find_which_implies_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(auto).
  cbn [ht_chain_seg].
  entailer_with ltac:(idtac).
Qed.

Lemma proof_of_ht_find_which_implies_wit_1 : ht_find_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_ht_find_which_implies_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_ht_remove_entail_wit_1_split_goal_1 : ht_remove_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_ht_remove_entail_wit_1_split_goal_2 : ht_remove_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_ht_remove_entail_wit_1 : ht_remove_entail_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  subst.
  pose proof (Z.rem_bound_pos (key_hash k) (Zlength ptrs) ltac:(lia) ltac:(lia)) as Hindex.
  entailer_with ltac:(tauto).
Qed.

Lemma proof_of_ht_remove_entail_wit_2 : ht_remove_entail_wit_2.
Proof.
  LLM_pre_process ltac:(auto).
  rewrite !hash_table_header_field_address.
  subst.
  Exists nil (Znth (Z.rem (key_hash k) (Zlength ptrs)) buckets
      inhabitant) (Znth (Z.rem (key_hash k) (Zlength ptrs)) ptrs 0).
  entailer_with ltac:(idtac).
  - rewrite derivable1_andp_elim2.
    sep_apply (PtrArray.full_split_to_missing_i bucks
      (Z.rem (key_hash k) (Zlength ptrs)) (Zlength ptrs) ptrs 0); try lia.
    unfold ht_chain_bseg; entailer_with ltac:(idtac).
  - simpl; apply Znth_indep; rewrite PreH8; lia.
Qed.

Lemma proof_of_ht_remove_entail_wit_5 : ht_remove_entail_wit_5.
Proof.
  LLM_pre_process ltac:(auto).
  rewrite !hash_table_header_field_address.
  rewrite derivable1_andp_elim2.
  Exists (pre ++ [(cur_k, cur_v)]) rest_tail cur_next.
  entailer_with ltac:(idtac).
  - pose proof (ht_chain_bseg_snoc storeK storeV
      (bucks + index * sizeof(PTR)) node_ref node cur_key cur_val
      cur_k cur_v pre PreH4) as Hsnoc.
    simpl eval_addr_expr in Hsnoc |- *.
    sep_apply_l_atomic Hsnoc.
    cancel.
  - intros pk pv Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin | [Heq | []]].
    + exact (PreH18 pk pv Hin).
    + injection Heq; intros; subst; exact PreH1.
  - rewrite PreH16, PreH3.
    rewrite <- app_assoc.
    simpl; reflexivity.
Qed.

Lemma proof_of_ht_remove_return_wit_1 : ht_remove_return_wit_1.
Proof.
  LLM_pre_process ltac:(auto).
  rewrite !hash_table_header_field_address.
  Right; subst node; destruct rest as [| [rk rv] tail].
  - etransitivity.
    + apply derivable1_andp_mono; [reflexivity |].
      sep_apply (ht_bucket_chains_bseg_merge storeK storeV
        index cap bucks ptrs buckets node_ref 0 pre nil); try lia; entailer_with ltac:(idtac); try reflexivity.
    + Intros head.
      rewrite app_nil_r in PreH13.
      assert (Hb : replace_Znth index pre buckets = buckets) by
        (rewrite <- PreH13; apply replace_Znth_Znth; lia).
      rewrite app_nil_r, Hb.
      assert (Hindex : index = key_hash k mod cap) by
        (rewrite PreH10, Z.rem_mod_nonneg by assumption; reflexivity).
      assert (Hget : m k = None) by
        (eapply buckets_abs_get_none_at; eauto).
      unfold ht_store_map, ht_store.
      Exists key_hash hash equal key_free value_free cap bucks buckets
        (replace_Znth index head ptrs).
      simpl eval_addr_expr.
      entailer_with ltac:(idtac).
      * rewrite logic_equiv_corable_andp_sepcon1;
          [entailer_with ltac:(idtac) | apply ht_specs_corable].
      * rewrite Zlength_replace_Znth; auto.
  - unfold ht_chain; simpl.
    andp_lift (“ 0 <> 0 ”); apply coq_prop_andp_left; intros; lia.
Qed.

Lemma proof_of_ht_remove_return_wit_2 : ht_remove_return_wit_2.
Proof.
  LLM_pre_process ltac:(auto).
  rewrite !hash_table_header_field_address.
  do 2 rewrite derivable1_andp_elim2.
  Left.
  assert (Hindex : index = key_hash k mod cap) by
    (rewrite PreH17, Z.rem_mod_nonneg by assumption; reflexivity).
  assert (Hbucket :
    Znth index buckets nil = pre ++ (cur_k, cur_v) :: rest_tail) by
    (rewrite PreH7 in PreH20; exact PreH20).
  assert (Hget : m k = Some cur_v) by
    (eapply (buckets_abs_get_some_at key_eq key_hash cap index buckets m
      k cur_k cur_v pre rest_tail); eauto; lia).
  destruct (buckets_remove_first_in_bucket key_eq key_hash
    cap index buckets pre rest_tail m k cur_k cur_v
    PreH21 PreH12 PreH9 PreH11 Hindex PreH14 Hbucket PreH22 PreH5
    PreH13 PreH15) as [new_m [Hremove [Hnew_abs [Hnew_hash Hnew_unique]]]].
  etransitivity.
  - apply derivable1_andp_mono; [reflexivity |].
    sep_apply (ht_bucket_chains_bseg_merge storeK storeV
      index cap bucks ptrs buckets node_ref cur_next pre rest_tail);
      try lia; entailer_with ltac:(idtac); try reflexivity.
  - Intros head.
    Exists cur_v new_m.
    unfold ht_store_map, ht_store.
    Exists key_hash hash equal key_free value_free cap bucks
      (replace_Znth index (pre ++ rest_tail) buckets)
      (replace_Znth index head ptrs).
    simpl eval_addr_expr.
    entailer_with ltac:(idtac).
    + rewrite logic_equiv_corable_andp_sepcon1;
        [entailer_with ltac:(idtac) | apply ht_specs_corable].
    + rewrite Zlength_replace_Znth; auto.
    + rewrite Zlength_replace_Znth; auto.
Qed.

Lemma proof_of_ht_remove_return_wit_3 : ht_remove_return_wit_3.
Proof.
  LLM_pre_process ltac:(auto).
  rewrite !hash_table_header_field_address.
  rewrite derivable1_andp_elim2.
  Left; subst cur_key.
  unfold entails_emp in PreH3.
  etransitivity.
  1: {
    apply derivable1_andp_mono; [reflexivity |].
    sep_apply (PreH3 key cur_k).
    elim_emp.
    reflexivity.
  }
  assert (Hindex : index = key_hash k mod cap) by
    (rewrite PreH16, Z.rem_mod_nonneg by assumption; reflexivity).
  assert (Hbucket :
    Znth index buckets nil = pre ++ (cur_k, cur_v) :: rest_tail) by
    (rewrite PreH6 in PreH19; exact PreH19).
  assert (Hget : m k = Some cur_v) by
    (eapply (buckets_abs_get_some_at key_eq key_hash cap index buckets m
      k cur_k cur_v pre rest_tail); eauto; lia).
  destruct (buckets_remove_first_in_bucket key_eq key_hash
    cap index buckets pre rest_tail m k cur_k cur_v
    PreH20 PreH11 PreH8 PreH10 Hindex PreH13 Hbucket PreH21 PreH4
    PreH12 PreH14) as [new_m [Hremove [Hnew_abs [Hnew_hash Hnew_unique]]]].
  etransitivity.
  - apply derivable1_andp_mono; [reflexivity |].
    sep_apply (ht_bucket_chains_bseg_merge storeK storeV
      index cap bucks ptrs buckets node_ref cur_next pre rest_tail);
      try lia; entailer_with ltac:(idtac); try reflexivity.
  - Intros head.
    Exists cur_v new_m.
    unfold ht_store_map, ht_store.
    Exists key_hash hash equal key_free value_free cap bucks
      (replace_Znth index (pre ++ rest_tail) buckets)
      (replace_Znth index head ptrs).
    simpl eval_addr_expr.
    entailer_with ltac:(idtac).
    + rewrite logic_equiv_corable_andp_sepcon1;
        [entailer_with ltac:(idtac) | apply ht_specs_corable].
    + rewrite Zlength_replace_Znth; auto.
    + rewrite Zlength_replace_Znth; auto.
Qed.

Lemma proof_of_ht_remove_return_wit_4 : ht_remove_return_wit_4.
Proof.
  LLM_pre_process ltac:(auto).
  do 3 rewrite derivable1_andp_elim2.
  subst cur_key.
  sep_apply (PreH3 key k cur_k); entailer_with ltac:(idtac).
  apply coq_prop_andp_left; intros Hfalse; contradiction.
Qed.

Lemma proof_of_ht_remove_return_wit_5 : ht_remove_return_wit_5.
Proof.
  LLM_pre_process ltac:(auto).
  rewrite !hash_table_header_field_address.
  rewrite derivable1_andp_elim2.
  Left.
  unfold entails_emp in PreH4.
  etransitivity.
  1: {
    apply derivable1_andp_mono; [reflexivity |].
    sep_apply (PreH4 cur_key cur_k).
    elim_emp.
    reflexivity.
  }
  assert (Hindex : index = key_hash k mod cap) by
    (rewrite PreH17, Z.rem_mod_nonneg by assumption; reflexivity).
  assert (Hbucket :
    Znth index buckets nil = pre ++ (cur_k, cur_v) :: rest_tail) by
    (rewrite PreH7 in PreH20; exact PreH20).
  assert (Hget : m k = Some cur_v) by
    (eapply (buckets_abs_get_some_at key_eq key_hash cap index buckets m
      k cur_k cur_v pre rest_tail); eauto; lia).
  destruct (buckets_remove_first_in_bucket key_eq key_hash
    cap index buckets pre rest_tail m k cur_k cur_v
    PreH21 PreH12 PreH9 PreH11 Hindex PreH14 Hbucket PreH22 PreH5
    PreH13 PreH15) as [new_m [Hremove [Hnew_abs [Hnew_hash Hnew_unique]]]].
  etransitivity.
  - apply derivable1_andp_mono; [reflexivity |].
    sep_apply (ht_bucket_chains_bseg_merge storeK storeV
      index cap bucks ptrs buckets node_ref cur_next pre rest_tail);
      try lia; entailer_with ltac:(idtac); try reflexivity.
  - Intros head.
    Exists cur_v new_m.
    unfold ht_store_map, ht_store.
    Exists key_hash hash equal key_free value_free cap bucks
      (replace_Znth index (pre ++ rest_tail) buckets)
      (replace_Znth index head ptrs).
    simpl eval_addr_expr.
    entailer_with ltac:(idtac).
    + rewrite logic_equiv_corable_andp_sepcon1;
        [entailer_with ltac:(idtac) | apply ht_specs_corable].
    + rewrite Zlength_replace_Znth; auto.
    + rewrite Zlength_replace_Znth; auto.
Qed.
