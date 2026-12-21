From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_goal.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_c_program.


Lemma proof_of_copy_atype_return_wit_1_nonnull : copy_atype_return_wit_1_nonnull.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (proj1 (TypeinferRCFrameCompat.missing_count_view M0 t n PreH1)).
  Exists (RCMap.retain M0 t).
  split_pure_spatial.
  - apply retain_world_count__copy_update; assumption.
  - split_pures; dump_pre_spatial.
    + reflexivity.
    + apply retain_normal__copy_update; split; [right; exact PreH6|reflexivity].
    + eapply retain_valid__copy_update; eauto.
    + apply RCMap.retain_preserves.
Qed.

Lemma proof_of_copy_atype_return_wit_2_null_split_goal_1 :
forall (M0: RcState) (t: Z) (PreH1 : (t = 0)) (PreH2 : (t = 0)) (PreH3 : (rc_valid M0 )),
  (rc_preserves M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply RCMap.preserves_refl.
Qed.

Lemma proof_of_copy_atype_return_wit_2_null_split_goal_2 :
forall (M0: RcState) (t: Z) (PreH1 : (t = 0)) (PreH2 : (t = 0)) (PreH3 : (rc_valid M0 )),
  (retain_rel M0 0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply retain_normal__copy_update; split; [left; reflexivity|].
  unfold RCMap.retain; destruct (Z.eq_dec 0 0); congruence.
Qed.

Lemma proof_of_copy_atype_return_wit_2_null : copy_atype_return_wit_2_null.
Proof.
  unfold copy_atype_return_wit_2_null. right.
  intros M0 t PreH1 PreH2 PreH3.
  pose proof (@proof_of_copy_atype_return_wit_2_null_split_goal_1 M0 t PreH1 PreH2 PreH3) as Hpart0.
  pose proof (@proof_of_copy_atype_return_wit_2_null_split_goal_2 M0 t PreH1 PreH2 PreH3) as Hpart1.
  Exists M0.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [assumption | reflexivity | congruence | lia].
Qed.

Lemma proof_of_free_atype_safety_wit_5_nonnull_split_goal_1 : free_atype_safety_wit_5_nonnull_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH4 as [[He [Hcl [Ha [Hr [Hl Hd]]]]] Hp].
  specialize (Hl t n PreH1).
  dump_pre_spatial. unfold rc_count in *; type_rcmap_reduce; cbn in *; lia.
Qed.

Lemma proof_of_free_atype_safety_wit_5_nonnull_split_goal_2 : free_atype_safety_wit_5_nonnull_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH4 as [[He [Hcl [Ha [Hr [Hl Hd]]]]] Hp].
  specialize (Hl t n PreH1).
  dump_pre_spatial. unfold rc_count in *; type_rcmap_reduce; cbn in *; lia.
Qed.

Lemma proof_of_free_atype_safety_wit_5_nonnull : free_atype_safety_wit_5_nonnull.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_free_atype_safety_wit_5_nonnull_split_goal_1 M0 t n PreH1 PreH2 PreH3 PreH4 PreH5) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_free_atype_safety_wit_5_nonnull_split_goal_2 M0 t n PreH1 PreH2 PreH3 PreH4 PreH5) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_free_atype_entail_wit_1_1_nonnull : free_atype_entail_wit_1_1_nonnull.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 n.
  split_pure_spatial.
  - unfold store_node_payload. rewrite PreH5, PreH8.
    cancel (store_world M_post_2).
    simpl eval_addr_expr. cancel.
  - split_pures; dump_pre_spatial; eauto using release_binary__release_children.
Qed.

Lemma proof_of_free_atype_entail_wit_1_2_nonnull : free_atype_entail_wit_1_2_nonnull.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 n.
  split_pure_spatial.
  - unfold store_node_payload. rewrite PreH5, PreH9.
    cancel (store_world M_post_2).
    simpl eval_addr_expr. cancel.
  - split_pures; dump_pre_spatial; eauto using release_binary__release_children.
Qed.

Lemma proof_of_free_atype_entail_wit_1_3_nonnull : free_atype_entail_wit_1_3_nonnull.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (rc_delete M0 t n) n.
  split_pure_spatial.
  - rewrite PreH3.
    sep_apply (proj1 (store_world_missing_at M0
      ((t,Tag)::(t,RefCount)::nil) t n PreH4
      ltac:(simpl; intros; intuition congruence))).
    sep_apply_l_atomic (delete_world__release_delete M0 t n).
    reduce_field_masks; try solve [exfalso; congruence];
      unfold store_type_field, store_node_payload;
      destruct (node_tag n) as [|[[z|z|]|z|]|z]; cbn; Intros; cancel; try reflexivity.
    all: contradiction.
  - split_pures; dump_pre_spatial.
    + apply release_leaf__release_delete; auto; lia.
    + apply rc_delete_valid__release_delete; auto; lia.
Qed.

Lemma proof_of_free_atype_return_wit_1_null_split_goal_1 :
forall (M0: RcState) (t: Z) (PreH1 : (t = 0)) (PreH2 : (t = 0)) (PreH3 : (rc_valid M0 )),
  (release_rel M0 0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply release_null__release_scalar.
Qed.

Lemma proof_of_free_atype_return_wit_1_null : free_atype_return_wit_1_null.
Proof.
  unfold free_atype_return_wit_1_null. right.
  intros M0 t PreH1 PreH2 PreH3.
  pose proof (@proof_of_free_atype_return_wit_1_null_split_goal_1 M0 t PreH1 PreH2 PreH3) as Hpart0.
  Exists M0.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [assumption | reflexivity | congruence | lia].
Qed.

Lemma proof_of_free_atype_return_wit_3_nonnull : free_atype_return_wit_3_nonnull.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (rc_decrement M0 t).
  split_pure_spatial.
  - sep_apply (proj1 (TypeinferRCFrameCompat.missing_count_view M0 t n PreH2)).
    unfold TypeinferRCFrameCompat.store_world_without_count. Intros m.
    sep_apply (decrement_world__release_decrement_open M0 t m ltac:(assumption)).
    cancel.
  - split_pures; dump_pre_spatial.
    + eapply release_decrement_rel__release_decrement_open; eauto; lia.
    + eapply rc_decrement_valid__release_decrement_open; eauto.
      * lia.
      * destruct PreH5 as [[He [Hcl [Ha [Hr [Hl Hd]]]]] Hp].
        specialize (Hl t n PreH2); unfold rc_count in *; type_rcmap_reduce; lia.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_3_nonnull_pure_split_goal_1 : free_atype_partial_solve_wit_3_nonnull_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_free_atype_partial_solve_wit_3_nonnull_pure : free_atype_partial_solve_wit_3_nonnull_pure.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_free_atype_partial_solve_wit_3_nonnull_pure_split_goal_1 M0 t n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_4_nonnull_pure_split_goal_1 : free_atype_partial_solve_wit_4_nonnull_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (delete_child_credit__release_children M0 t n (node_a n)
    ltac:(assumption) ltac:(assumption)
    ltac:(rewrite node_children_binary__release_children by auto; simpl; auto))
    as [Hcredit [nq Hnode]].
  exact (live_nonzero__right_variable (rc_delete M0 t n)
    (node_a n) nq ltac:(assumption) Hnode).
Qed.

Lemma proof_of_free_atype_partial_solve_wit_4_nonnull_pure_split_goal_2 : free_atype_partial_solve_wit_4_nonnull_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj1 (delete_child_credit__release_children M0 t n (node_a n)
    ltac:(assumption) ltac:(assumption)
    ltac:(rewrite node_children_binary__release_children by auto; simpl; auto))).
  lia.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_4_nonnull_pure : free_atype_partial_solve_wit_4_nonnull_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_free_atype_partial_solve_wit_4_nonnull_pure_split_goal_1 M0 t n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_free_atype_partial_solve_wit_4_nonnull_pure_split_goal_2 M0 t n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_5_nonnull_pure_split_goal_1 : free_atype_partial_solve_wit_5_nonnull_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (release_second_child__release_children M0 t n M_post
    ltac:(assumption) ltac:(assumption) ltac:(auto)
    ltac:(assumption) ltac:(assumption) ltac:(assumption))
    as [Hcredit [nq Hnode]].
  exact (live_nonzero__right_variable M_post (node_b n) nq
    ltac:(assumption) Hnode).
Qed.

Lemma proof_of_free_atype_partial_solve_wit_5_nonnull_pure_split_goal_2 : free_atype_partial_solve_wit_5_nonnull_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj1 (release_second_child__release_children M0 t n M_post
    ltac:(assumption) ltac:(assumption) ltac:(auto)
    ltac:(assumption) ltac:(assumption) ltac:(assumption))).
  lia.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_5_nonnull_pure : free_atype_partial_solve_wit_5_nonnull_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_free_atype_partial_solve_wit_5_nonnull_pure_split_goal_1 M0 t n M_post PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_free_atype_partial_solve_wit_5_nonnull_pure_split_goal_2 M0 t n M_post PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_6_nonnull_pure_split_goal_1 : free_atype_partial_solve_wit_6_nonnull_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_free_atype_partial_solve_wit_6_nonnull_pure : free_atype_partial_solve_wit_6_nonnull_pure.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_free_atype_partial_solve_wit_6_nonnull_pure_split_goal_1 M0 t n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_7_nonnull_pure_split_goal_1 : free_atype_partial_solve_wit_7_nonnull_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (delete_child_credit__release_children M0 t n (node_a n)
    ltac:(assumption) ltac:(assumption)
    ltac:(rewrite node_children_binary__release_children by auto; simpl; auto))
    as [Hcredit [nq Hnode]].
  exact (live_nonzero__right_variable (rc_delete M0 t n)
    (node_a n) nq ltac:(assumption) Hnode).
Qed.

Lemma proof_of_free_atype_partial_solve_wit_7_nonnull_pure_split_goal_2 : free_atype_partial_solve_wit_7_nonnull_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj1 (delete_child_credit__release_children M0 t n (node_a n)
    ltac:(assumption) ltac:(assumption)
    ltac:(rewrite node_children_binary__release_children by auto; simpl; auto))).
  lia.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_7_nonnull_pure : free_atype_partial_solve_wit_7_nonnull_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_free_atype_partial_solve_wit_7_nonnull_pure_split_goal_1 M0 t n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_free_atype_partial_solve_wit_7_nonnull_pure_split_goal_2 M0 t n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_8_nonnull_pure_split_goal_1 : free_atype_partial_solve_wit_8_nonnull_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (release_second_child__release_children M0 t n M_post
    ltac:(assumption) ltac:(assumption) ltac:(auto)
    ltac:(assumption) ltac:(assumption) ltac:(assumption))
    as [Hcredit [nq Hnode]].
  exact (live_nonzero__right_variable M_post (node_b n) nq
    ltac:(assumption) Hnode).
Qed.

Lemma proof_of_free_atype_partial_solve_wit_8_nonnull_pure_split_goal_2 : free_atype_partial_solve_wit_8_nonnull_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj1 (release_second_child__release_children M0 t n M_post
    ltac:(assumption) ltac:(assumption) ltac:(auto)
    ltac:(assumption) ltac:(assumption) ltac:(assumption))).
  lia.
Qed.

Lemma proof_of_free_atype_partial_solve_wit_8_nonnull_pure : free_atype_partial_solve_wit_8_nonnull_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_free_atype_partial_solve_wit_8_nonnull_pure_split_goal_1 M0 t n M_post PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_free_atype_partial_solve_wit_8_nonnull_pure_split_goal_2 M0 t n M_post PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_free_atype_which_implies_wit_1_split_goal_1 : free_atype_which_implies_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply rc_delete_valid__release_delete; eauto; lia.
Qed.

Lemma proof_of_free_atype_which_implies_wit_1_split_goal_spatial : free_atype_which_implies_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (proj1 (store_world_missing_at M0
    ((t,Payload1)::(t,Payload0)::(t,Tag)::(t,RefCount)::nil) t n PreH2
    ltac:(simpl; intros; intuition congruence))).
  sep_apply_l_atomic (delete_world__release_delete M0 t n).
  reduce_field_masks; try solve [exfalso; congruence];
    cbn; Intros; cancel; try reflexivity.
  all: contradiction.
Qed.

Lemma proof_of_free_atype_which_implies_wit_1 : free_atype_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_free_atype_which_implies_wit_1_split_goal_spatial M0 n t PreH1 PreH2 PreH3 PreH4 PreH5) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_free_atype_which_implies_wit_1_split_goal_1 M0 n t PreH1 PreH2 PreH3 PreH4 PreH5) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_free_atype_which_implies_wit_2_split_goal_1 : free_atype_which_implies_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply rc_delete_valid__release_delete; eauto; lia.
Qed.

Lemma proof_of_free_atype_which_implies_wit_2_split_goal_spatial : free_atype_which_implies_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (proj1 (store_world_missing_at M0
    ((t,Payload1)::(t,Payload0)::(t,Tag)::(t,RefCount)::nil) t n PreH2
    ltac:(simpl; intros; intuition congruence))).
  sep_apply_l_atomic (delete_world__release_delete M0 t n).
  reduce_field_masks; try solve [exfalso; congruence];
    cbn; Intros; cancel; try reflexivity.
  all: contradiction.
Qed.

Lemma proof_of_free_atype_which_implies_wit_2 : free_atype_which_implies_wit_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_free_atype_which_implies_wit_2_split_goal_spatial M0 n t PreH1 PreH2 PreH3 PreH4 PreH5) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_free_atype_which_implies_wit_2_split_goal_1 M0 n t PreH1 PreH2 PreH3 PreH4 PreH5) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

