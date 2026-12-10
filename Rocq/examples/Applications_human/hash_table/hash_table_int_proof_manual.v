From Stdlib Require Import FunctionalExtensionality.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hash_table Require Import
  hash_table_lib hash_table_int_lib hash_table_int_def hash_table_int_goal.

Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

Lemma proof_of_ht_int_round_trip_return_wit_1 : ht_int_round_trip_return_wit_1.
Proof.
  unfold ht_int_round_trip_return_wit_1.
  left.
  intros h capacity key value removed inserted result actual final
    Hget Hremove -> Hmin Hmax Hinsert.
  pose proof (proj1 (Hinsert key) eq_refl) as Hvalue.
  rewrite Hget in Hvalue.
  injection Hvalue as ->.
  assert (final = empty_mapping) as ->.
  {
    apply functional_extensionality. intro query.
    destruct (Z.eq_dec query key) as [Heq | Hneq].
    - exact (proj1 (Hremove query) Heq).
    - rewrite (proj2 (Hremove query) Hneq).
      exact (proj2 (Hinsert query) Hneq).
  }
  intros.
  apply derivable1s_andp_intros.
  - apply derivable1s_coq_prop_r. apply signed_last_nbits_eq; lia.
  - apply derivable1_andp_elim1.
Qed.

Lemma proof_of_ht_int_round_trip_return_wit_2 : ht_int_round_trip_return_wit_2.
Proof.
  unfold ht_int_round_trip_return_wit_2.
  left.
  intros h capacity key value removed inserted result Hget _ Hinsert.
  pose proof (proj1 (Hinsert key) eq_refl) as Hvalue.
  rewrite Hget in Hvalue.
  discriminate.
Qed.

Lemma ht_int_key_hash_range key : 0 <= ht_int_key_hash key <= UINT_MAX.
Proof.
  unfold ht_int_key_hash.
  set (lo := unsigned_last_nbits key 32).
  set (hi := Z.shiftr (unsigned_last_nbits key 64) 32).
  assert (Hlo : 0 <= lo < 2 ^ 32).
  { apply unsigned_Lastnbits_range. lia. }
  assert (Hhi : 0 <= hi < 2 ^ 32).
  {
    unfold hi.
    rewrite Z.shiftr_div_pow2 by lia.
    pose proof (unsigned_Lastnbits_range key 64 ltac:(lia)) as Hr.
    split.
    - apply Z.div_pos; lia.
    - apply Z.div_lt_upper_bound; lia.
  }
  assert (Hx : Z.shiftr (Z.lxor lo hi) 32 = 0).
  {
    rewrite Z.shiftr_lxor.
    rewrite !Z.shiftr_div_pow2 by lia.
    rewrite (Z.div_small lo), (Z.div_small hi) by assumption.
    reflexivity.
  }
  rewrite Z.shiftr_div_pow2 in Hx by lia.
  apply Z.div_small_iff in Hx; lia.
Qed.

Lemma ht_int_slot_free : TT |-- ht_free_spec ht_int_slot 0.
Proof.
  unfold ht_free_spec.
  Left.
  apply derivable1s_coq_prop_r.
  split; [reflexivity |].
  intros slot value.
  unfold entails_emp, ht_int_slot.
  apply derivable1_andp_elim2.
Qed.

Lemma ht_int_hash_spec hash :
  func_ptr_spec hash Specs.ht_int_hash.default |--
  ht_hash_spec ht_int_slot ht_int_key_hash hash.
Proof.
  unfold Specs.ht_int_hash.default, ht_hash_spec.
  apply func_ptr_spec_mono.
  intros F.
  unfold HoareFun.
  intros st H key slot.
  pose proof (frame_rule_sound _ _ _ (ht_int_slot slot key) st (H slot)) as Hframed.
  unshelve eapply (HoareExpr_mono _ _ _ _ _ eq_refl _ _ _ st Hframed).
  - unfold Basics.flip, ht_int_slot.
    entailer_with ltac:(lia).
  - intros ret.
    simpl.
    unfold ht_int_slot.
    pose proof (ht_int_key_hash_range key) as Hrange.
    entailer!.
    unfold ht_int_key_hash. destruct H1 as [Heq _].
    now rewrite <- Heq.
Qed.

Lemma ht_int_equal_spec equal :
  func_ptr_spec equal Specs.ht_ptr_equal.default |--
  ht_equal_spec ht_int_slot (@eq Z) equal.
Proof.
  unfold Specs.ht_ptr_equal.default, ht_equal_spec.
  apply func_ptr_spec_mono.
  intros F.
  unfold HoareFun.
  intros st H a b [x y].
  pose proof (frame_rule_sound _ _ _ (ht_int_slot x a ** ht_int_slot y b) st (H (x, y))) as Hframed.
  unshelve eapply (HoareExpr_mono _ _ _ _ _ eq_refl _ _ _ st Hframed).
  - unfold Basics.flip. simpl. entailer!.
  - intros ret.
    simpl.
    unfold ht_int_slot.
    Intros.
    Split.
    + Left. entailer!.
    + Right. entailer!.
Qed.

Lemma proof_of_ht_init_key_eq_is_eq_entail_int_map :
  ht_init_key_eq_is_eq_entail_int_map.
Proof.
  unfold ht_init_key_eq_is_eq_entail_int_map, ht_int_map.
  intros. Intros. subst key_free value_free hash equal.
  Exists Z Z ht_int_slot ht_int_slot ht_int_key_hash.
  apply sepcon_cancel_end.
  - repeat lazymatch goal with
    | |- _ |-- andp _ _ => apply derivable1s_andp_intros
    end; try solve [entailer!].
    + etransitivity; [| apply ht_int_slot_free]. entailer!.
    + etransitivity; [| apply ht_int_slot_free]. entailer!.
    + etransitivity; [| apply ht_int_equal_spec].
      etransitivity; [apply derivable1_andp_elim2 | apply derivable1_andp_elim1].
    + etransitivity; [| apply ht_int_hash_spec].
      etransitivity; [apply derivable1_andp_elim2 | apply derivable1_andp_elim2].
  - apply_sepcon_adjoint. elim_emp. reflexivity.
Qed.

Lemma proof_of_ht_add_key_eq_is_eq_entail_int_map :
  ht_add_key_eq_is_eq_entail_int_map.
Proof.
  unfold ht_add_key_eq_is_eq_entail_int_map, ht_int_map.
  intros. Intros.
  Exists Z Z ht_int_slot ht_int_slot m key val.
  apply sepcon_cancel_end.
  - unfold ht_int_slot. entailer!.
  - apply_sepcon_adjoint. elim_emp. reflexivity.
Qed.

Lemma proof_of_ht_remove_key_eq_is_eq_entail_int_map :
  ht_remove_key_eq_is_eq_entail_int_map.
Proof.
  unfold ht_remove_key_eq_is_eq_entail_int_map, ht_int_map.
  intros. Intros.
  Exists Z Z ht_int_slot ht_int_slot m key.
  apply sepcon_cancel_end.
  - unfold ht_int_slot. entailer!.
  - apply derivable1s_allp_r. intro retval.
    apply_sepcon_adjoint. elim_emp.
    unfold ht_int_slot.
    Split.
    + Intros v new_m. Left. Exists v new_m. entailer!.
    + Right. entailer!.
Qed.

Lemma proof_of_ht_remove_default_entail_key_eq_is_eq : ht_remove_default_entail_key_eq_is_eq.
Proof.
  LLM_pre_process ltac:(auto).
  Exists K V storeK storeV (@eq K) m k.
  entailer_with ltac:(idtac).
  wand_elim; cancel.
Qed.

Lemma proof_of_ht_find_default_entail_key_eq_is_eq : ht_find_default_entail_key_eq_is_eq.
Proof.
  LLM_pre_process ltac:(auto).
  Exists K V storeK storeV (@eq K) m k.
  entailer_with ltac:(idtac).
  wand_elim; cancel.
Qed.

Lemma proof_of_ht_add_default_entail_key_eq_is_eq : ht_add_default_entail_key_eq_is_eq.
Proof.
  LLM_pre_process ltac:(auto).
  Exists K V storeK storeV (@eq K) m k v.
  entailer_with ltac:(idtac).
  wand_elim; cancel.
Qed.

Lemma proof_of_ht_init_default_entail_key_eq_is_eq : ht_init_default_entail_key_eq_is_eq.
Proof.
  LLM_pre_process ltac:(auto).
  Exists K V storeK storeV (@eq K) key_hash.
  entailer_with ltac:(idtac).
  - wand_elim; cancel.
  - unfold key_eq_hash_compatible. intros a b ->. reflexivity.
  - unfold key_eq_equiv. typeclasses eauto.
Qed.
