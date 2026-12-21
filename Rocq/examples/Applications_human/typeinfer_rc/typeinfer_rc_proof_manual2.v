From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_goal.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_lib.
Local Open Scope sac.
#[local] Existing Instance typeinfer_rc_c_program.ProgramCEnv.

Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_proof_manual1.

Lemma proof_of_atype_unify_entail_wit_1_2_split_goal_1 : atype_unify_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify_entail_wit_1_2 : atype_unify_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify_entail_wit_1_2_split_goal_1.
Qed.

Lemma proof_of_atype_unify_entail_wit_2_1_split_goal_1 : atype_unify_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify_entail_wit_2_1 : atype_unify_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_atype_unify_return_wit_1_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (M_post: RcState) (s_post: sol) (retval: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval = 0)) (PreH5 : (unify_rel tr1 tr2 s s_post )) (PreH6 : (infer_result 1 M0 s t1 t2 retval M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M0 M_post )) (PreH9 : (rc_reservations_same M0 M_post )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M0 t1 n )) (PreH14 : (rc_valid M0 )) (PreH15 : (store_type M0 t1 tr1 )) (PreH16 : (store_type M0 t2 tr2 )) (PreH17 : (rc_capacity 0 M0 s t1 t2 )),
  (infer_result 0 M0 s t1 t2 0 M_post s_post ).
Proof. Abort.

Lemma proof_of_atype_unify_return_wit_1 : atype_unify_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using direct_stage_result__stage0_direct.
Qed.

Lemma proof_of_atype_unify_return_wit_2_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (M_post: RcState) (s_post: sol) (retval: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval <> 0)) (PreH5 : (infer_result 1 M0 s t1 t2 retval M_post s_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M0 M_post )) (PreH8 : (rc_reservations_same M0 M_post )) (PreH9 : ((node_tag (n)) <> 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M0 t1 n )) (PreH13 : (rc_valid M0 )) (PreH14 : (store_type M0 t1 tr1 )) (PreH15 : (store_type M0 t2 tr2 )) (PreH16 : (rc_capacity 0 M0 s t1 t2 )),
  (infer_result 0 M0 s t1 t2 retval M_post s_post ).
Proof. Abort.

Lemma proof_of_atype_unify_return_wit_2 : atype_unify_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using direct_stage_result__stage0_direct.
Qed.

Lemma proof_of_atype_unify_return_wit_3_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 = 0)) (PreH6 : (unify_rel tr1 tr2 s s_post )) (PreH7 : (infer_result 1 M0 s t1 t2 retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M0 M_post )) (PreH10 : (rc_reservations_same M0 M_post )) (PreH11 : (retval = 0)) (PreH12 : forall (tr: TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH13 : ((node_a (n)) < 100)) (PreH14 : (0 <= (node_a (n)))) (PreH15 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (n = (Node (3) ((node_a (n))) (0)))) (PreH17 : (tr1 = (TVar ((node_a (n)))))) (PreH18 : ((node_tag (n)) = 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M0 t1 n )) (PreH22 : (rc_valid M0 )) (PreH23 : (store_type M0 t1 tr1 )) (PreH24 : (store_type M0 t2 tr2 )) (PreH25 : (rc_capacity 0 M0 s t1 t2 )) (PreH26 : (retval = 0)),
  (infer_result 0 M0 s t1 t2 0 M_post s_post ).
Proof. Abort.

Lemma proof_of_atype_unify_return_wit_3 : atype_unify_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using direct_stage_result__stage0_direct.
    eapply direct_stage_result__stage0_direct with (np := n); eauto; right; apply empty_slot__stage0_direct; assumption.
Qed.

Lemma proof_of_atype_unify_return_wit_4_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (node_at M_post t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 <> 0)) (PreH6 : (infer_result 1 M0 s t1 t2 retval_2 M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M0 M_post )) (PreH9 : (rc_reservations_same M0 M_post )) (PreH10 : (retval = 0)) (PreH11 : forall (tr: TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH12 : ((node_a (n)) < 100)) (PreH13 : (0 <= (node_a (n)))) (PreH14 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (n = (Node (3) ((node_a (n))) (0)))) (PreH16 : (tr1 = (TVar ((node_a (n)))))) (PreH17 : ((node_tag (n)) = 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M0 t1 n )) (PreH21 : (rc_valid M0 )) (PreH22 : (store_type M0 t1 tr1 )) (PreH23 : (store_type M0 t2 tr2 )) (PreH24 : (rc_capacity 0 M0 s t1 t2 )) (PreH25 : (retval = 0)),
  (infer_result 0 M0 s t1 t2 retval_2 M_post s_post ).
Proof. Abort.

Lemma proof_of_atype_unify_return_wit_4 : atype_unify_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using direct_stage_result__stage0_direct.
    eapply direct_stage_result__stage0_direct with (np := n); eauto; right; apply empty_slot__stage0_direct; assumption.
Qed.

Lemma proof_of_atype_unify_return_wit_5 : atype_unify_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (repr_decode__representative_cleanup _ _ _ _ _ PreH20) as [trtmp Hdtmp].
  destruct (temporary_release__representative_cleanup _ _ _ _ _ _
    PreH38 PreH21 PreH12 Hdtmp PreH25 PreH13 PreH14 PreH1) as [Hdec [Hpres Hsame]].
  destruct (decoded_node__stage0_direct M0 t2 tr2 PreH40) as [nq2 Hq2].
  Exists M_post_3 s_post.
  split_pure_spatial.
  - rewrite Hdec.
    sep_apply_l_atomic (solution_cleanup__representative_cleanup M_post_2 retval_2 (&("res")) s_post).
    cancel.
  - split_pures; dump_pre_spatial; auto.
    + rewrite PreH33. eapply unify_repr_left__representative_cleanup; eauto.
    + eapply infer_repr_left__representative_cleanup with (nq := nq2); eauto.
Qed.

Lemma proof_of_atype_unify_return_wit_6 : atype_unify_return_wit_6.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (repr_decode__representative_cleanup _ _ _ _ _ PreH19) as [trtmp Hdtmp].
  destruct (temporary_release__representative_cleanup _ _ _ _ _ _
    PreH37 PreH20 PreH11 Hdtmp PreH24 PreH12 PreH13 PreH1) as [Hdec [Hpres Hsame]].
  destruct (decoded_node__stage0_direct M0 t2 tr2 PreH39) as [nq2 Hq2].
  Exists M_post_3 s_post.
  split_pure_spatial.
  - rewrite Hdec.
    sep_apply_l_atomic (solution_cleanup__representative_cleanup M_post_2 retval_2 (&("res")) s_post).
    cancel.
  - split_pures; dump_pre_spatial; auto.
    eapply infer_repr_left__representative_cleanup with (nq := nq2); eauto.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_4_pure_split_goal_1 : atype_unify_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (repr_entry_left__representative_entry M0 s t1 t2 (node_a n) tr2) as He.
  assert (Hs : s (node_a n) <> None) by (unfold solution_at in *; congruence).
  destruct (He ltac:(assumption) ltac:(assumption) Hs ltac:(assumption)) as [Hsafe Hnext].
  intros q out_tr [Hd Hr].
  cbn [node_a] in Hr.
  eapply repr_headroom__representative_entry; eauto.
Qed.


Lemma proof_of_atype_unify_partial_solve_wit_4_pure : atype_unify_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify_partial_solve_wit_4_pure_split_goal_1.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_5_pure_split_goal_1 : atype_unify_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply repr_terminal_self__representative_entry; eauto.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_5_pure_split_goal_2 : atype_unify_partial_solve_wit_5_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (repr_entry_left__representative_entry M0 s t1 t2 (node_a n) tr2) as He.
  assert (Hs : s (node_a n) <> None) by (unfold solution_at in *; congruence).
  destruct (He ltac:(assumption) ltac:(assumption) Hs ltac:(assumption)) as [Hsafe Hnext].
  eapply Hnext; eauto.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_5_pure : atype_unify_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify_partial_solve_wit_5_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify_partial_solve_wit_5_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_6_pure_split_goal_1 : atype_unify_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_live__stage1_direct M_post_2 retval_2 tr_out ltac:(assumption)) as [nd Hnd].
  exact (live_nonzero__right_variable M_post_2 retval_2 nd ltac:(assumption) Hnd).
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_6_pure_split_goal_2 : atype_unify_partial_solve_wit_6_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_live__stage1_direct M_post_2 retval_2 tr_out PreH5) as [nd Hnd].
  pose proof (live_nonzero__right_variable M_post_2 retval_2 nd PreH12 Hnd) as Hp.
  exact (proj1 (retained_credit__representative_cleanup
    M0 M_post M_post_2 retval_2 PreH38 PreH12 PreH25 PreH14 Hp)).
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_6_pure : atype_unify_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify_partial_solve_wit_6_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify_partial_solve_wit_6_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_7_pure_split_goal_1 : atype_unify_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_live__stage1_direct M_post_2 retval_2 tr_out ltac:(assumption)) as [nd Hnd].
  exact (live_nonzero__right_variable M_post_2 retval_2 nd ltac:(assumption) Hnd).
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_7_pure_split_goal_2 : atype_unify_partial_solve_wit_7_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_live__stage1_direct M_post_2 retval_2 tr_out PreH5) as [nd Hnd].
  pose proof (live_nonzero__right_variable M_post_2 retval_2 nd PreH11 Hnd) as Hp.
  exact (proj1 (retained_credit__representative_cleanup
    M0 M_post M_post_2 retval_2 PreH37 PreH11 PreH24 PreH13 Hp)).
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_7_pure : atype_unify_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify_partial_solve_wit_7_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify_partial_solve_wit_7_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_8_pure_split_goal_1 : atype_unify_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply repr_empty__stage1_direct; eauto.
  apply empty_slot__stage1_direct; assumption.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_8_pure_split_goal_2 : atype_unify_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply direct_stage_capacity__stage0_direct; eauto.
  right; cbn; apply empty_slot__stage1_direct; assumption.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_8_pure : atype_unify_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify_partial_solve_wit_8_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_9_pure_split_goal_1 : atype_unify_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply repr_nonvar__stage1_direct; eauto.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_9_pure_split_goal_2 : atype_unify_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply direct_stage_capacity__stage0_direct; eauto.
Qed.

Lemma proof_of_atype_unify_partial_solve_wit_9_pure : atype_unify_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_atype_unify_partial_solve_wit_9_pure_split_goal_1 M0 s tr1 tr2 t1 t2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_atype_unify_partial_solve_wit_9_pure_split_goal_2 M0 s tr1 tr2 t1 t2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_atype_unify1_entail_wit_1_2_split_goal_1 : atype_unify1_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify1_entail_wit_1_2 : atype_unify1_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify1_entail_wit_1_2_split_goal_1.
Qed.

Lemma proof_of_atype_unify1_entail_wit_2_1_split_goal_1 : atype_unify1_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify1_entail_wit_2_1 : atype_unify1_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify1_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_atype_unify1_return_wit_1_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (M_post: RcState) (s_post: sol) (retval: Z) (PreH1 : (node_at M_post t2 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval = 0)) (PreH5 : (unify_rel tr1 tr2 s s_post )) (PreH6 : (infer_result 2 M0 s t1 t2 retval M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M0 M_post )) (PreH9 : (rc_reservations_same M0 M_post )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M0 t2 n )) (PreH14 : (rc_valid M0 )) (PreH15 : (store_type M0 t1 tr1 )) (PreH16 : (store_type M0 t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (rc_capacity 1 M0 s t1 t2 )),
  (infer_result 1 M0 s t1 t2 0 M_post s_post ).
Proof. Abort.

Lemma proof_of_atype_unify1_return_wit_1 : atype_unify1_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using direct_result__stage1_direct.
Qed.

Lemma proof_of_atype_unify1_return_wit_2_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (M_post: RcState) (s_post: sol) (retval: Z) (PreH1 : (node_at M_post t2 n )) (PreH2 : (store_type M_post t2 tr2 )) (PreH3 : (store_type M_post t1 tr1 )) (PreH4 : (retval <> 0)) (PreH5 : (infer_result 2 M0 s t1 t2 retval M_post s_post )) (PreH6 : (rc_valid M_post )) (PreH7 : (rc_preserves M0 M_post )) (PreH8 : (rc_reservations_same M0 M_post )) (PreH9 : ((node_tag (n)) <> 3)) (PreH10 : ((node_tag (n)) <= 3)) (PreH11 : (0 <= (node_tag (n)))) (PreH12 : (node_at M0 t2 n )) (PreH13 : (rc_valid M0 )) (PreH14 : (store_type M0 t1 tr1 )) (PreH15 : (store_type M0 t2 tr2 )) (PreH16 : (repr_rel_node s tr1 tr1 )) (PreH17 : (rc_capacity 1 M0 s t1 t2 )),
  (infer_result 1 M0 s t1 t2 retval M_post s_post ).
Proof. Abort.

Lemma proof_of_atype_unify1_return_wit_2 : atype_unify1_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using direct_result__stage1_direct.
Qed.

Lemma proof_of_atype_unify1_return_wit_3_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 = 0)) (PreH6 : (unify_rel tr1 tr2 s s_post )) (PreH7 : (infer_result 2 M0 s t1 t2 retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M0 M_post )) (PreH10 : (rc_reservations_same M0 M_post )) (PreH11 : (retval = 0)) (PreH12 : forall (tr: TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH13 : ((node_a (n)) < 100)) (PreH14 : (0 <= (node_a (n)))) (PreH15 : (node_at M0 t2 (Node (3) ((node_a (n))) (0)) )) (PreH16 : (n = (Node (3) ((node_a (n))) (0)))) (PreH17 : (tr2 = (TVar ((node_a (n)))))) (PreH18 : ((node_tag (n)) = 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M0 t2 n )) (PreH22 : (rc_valid M0 )) (PreH23 : (store_type M0 t1 tr1 )) (PreH24 : (store_type M0 t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (rc_capacity 1 M0 s t1 t2 )) (PreH27 : (retval = 0)),
  (infer_result 1 M0 s t1 t2 0 M_post s_post ).
Proof. Abort.

Lemma proof_of_atype_unify1_return_wit_3 : atype_unify1_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using direct_result__stage1_direct.
    eapply direct_result__stage1_direct with (tr := tr1) (nq := n); eauto; right; apply empty_slot__stage1_direct; assumption.
Qed.

Lemma proof_of_atype_unify1_return_wit_4_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n )) (PreH2 : (node_at M_post t2 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (retval_2 <> 0)) (PreH6 : (infer_result 2 M0 s t1 t2 retval_2 M_post s_post )) (PreH7 : (rc_valid M_post )) (PreH8 : (rc_preserves M0 M_post )) (PreH9 : (rc_reservations_same M0 M_post )) (PreH10 : (retval = 0)) (PreH11 : forall (tr: TypeTree), ~((solution_at s (node_a (n)) tr ))) (PreH12 : ((node_a (n)) < 100)) (PreH13 : (0 <= (node_a (n)))) (PreH14 : (node_at M0 t2 (Node (3) ((node_a (n))) (0)) )) (PreH15 : (n = (Node (3) ((node_a (n))) (0)))) (PreH16 : (tr2 = (TVar ((node_a (n)))))) (PreH17 : ((node_tag (n)) = 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M0 t2 n )) (PreH21 : (rc_valid M0 )) (PreH22 : (store_type M0 t1 tr1 )) (PreH23 : (store_type M0 t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (rc_capacity 1 M0 s t1 t2 )) (PreH26 : (retval = 0)),
  (infer_result 1 M0 s t1 t2 retval_2 M_post s_post ).
Proof. Abort.

Lemma proof_of_atype_unify1_return_wit_4 : atype_unify1_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using direct_result__stage1_direct.
    eapply direct_result__stage1_direct with (tr := tr1) (nq := n); eauto; right; apply empty_slot__stage1_direct; assumption.
Qed.

Lemma proof_of_atype_unify1_return_wit_5 : atype_unify1_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (repr_decode__representative_cleanup _ _ _ _ _ PreH20) as [trtmp Hdtmp].
  destruct (temporary_release__representative_cleanup _ _ _ _ _ _
    PreH38 PreH21 PreH12 Hdtmp PreH25 PreH13 PreH14 PreH1) as [Hdec [Hpres Hsame]].
  destruct (decoded_node__stage0_direct M0 t1 tr1 PreH39) as [np Hnp].
  Exists M_post_3 s_post.
  split_pure_spatial.
  - rewrite Hdec.
    sep_apply_l_atomic (solution_cleanup__representative_cleanup M_post_2 retval_2 (&("res")) s_post).
    cancel.
  - split_pures; dump_pre_spatial; auto.
    + rewrite PreH33. eapply unify_repr_right__representative_cleanup; eauto.
    + eapply infer_repr_right__representative_cleanup with (np := np); eauto.
Qed.

Lemma proof_of_atype_unify1_return_wit_6 : atype_unify1_return_wit_6.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (repr_decode__representative_cleanup _ _ _ _ _ PreH19) as [trtmp Hdtmp].
  destruct (temporary_release__representative_cleanup _ _ _ _ _ _
    PreH37 PreH20 PreH11 Hdtmp PreH24 PreH12 PreH13 PreH1) as [Hdec [Hpres Hsame]].
  destruct (decoded_node__stage0_direct M0 t1 tr1 PreH38) as [np Hnp].
  Exists M_post_3 s_post.
  split_pure_spatial.
  - rewrite Hdec.
    sep_apply_l_atomic (solution_cleanup__representative_cleanup M_post_2 retval_2 (&("res")) s_post).
    cancel.
  - split_pures; dump_pre_spatial; auto.
    eapply infer_repr_right__representative_cleanup with (np := np); eauto.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_4_pure_split_goal_1 : atype_unify1_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (repr_entry_right__representative_entry M0 s t1 t2 (node_a n) tr1) as He.
  assert (Hs : s (node_a n) <> None) by (unfold solution_at in *; congruence).
  destruct (He ltac:(assumption) ltac:(assumption) Hs ltac:(assumption)) as [Hsafe Hnext].
  intros q out_tr [Hd Hr].
  cbn [node_a] in Hr.
  eapply repr_headroom__representative_entry; eauto.
Qed.


Lemma proof_of_atype_unify1_partial_solve_wit_4_pure : atype_unify1_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify1_partial_solve_wit_4_pure_split_goal_1.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_5_pure_split_goal_1 : atype_unify1_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply repr_terminal_self__representative_entry; eauto.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_5_pure_split_goal_2 : atype_unify1_partial_solve_wit_5_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (repr_entry_right__representative_entry M0 s t1 t2 (node_a n) tr1) as He.
  assert (Hs : s (node_a n) <> None) by (unfold solution_at in *; congruence).
  destruct (He ltac:(assumption) ltac:(assumption) Hs ltac:(assumption)) as [Hsafe Hnext].
  eapply Hnext; eauto.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_5_pure : atype_unify1_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify1_partial_solve_wit_5_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify1_partial_solve_wit_5_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_6_pure_split_goal_1 : atype_unify1_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_live__stage1_direct M_post_2 retval_2 tr_out PreH5) as [nd Hnd].
  exact (live_nonzero__right_variable M_post_2 retval_2 nd PreH12 Hnd).
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_6_pure_split_goal_2 : atype_unify1_partial_solve_wit_6_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_live__stage1_direct M_post_2 retval_2 tr_out PreH5) as [nd Hnd].
  pose proof (live_nonzero__right_variable M_post_2 retval_2 nd PreH12 Hnd) as Hp.
  exact (proj1 (retained_credit__representative_cleanup
    M0 M_post M_post_2 retval_2 PreH38 PreH12 PreH25 PreH14 Hp)).
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_6_pure : atype_unify1_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify1_partial_solve_wit_6_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify1_partial_solve_wit_6_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_7_pure_split_goal_1 : atype_unify1_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_live__stage1_direct M_post_2 retval_2 tr_out PreH5) as [nd Hnd].
  exact (live_nonzero__right_variable M_post_2 retval_2 nd PreH11 Hnd).
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_7_pure_split_goal_2 : atype_unify1_partial_solve_wit_7_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_live__stage1_direct M_post_2 retval_2 tr_out PreH5) as [nd Hnd].
  pose proof (live_nonzero__right_variable M_post_2 retval_2 nd PreH11 Hnd) as Hp.
  exact (proj1 (retained_credit__representative_cleanup
    M0 M_post M_post_2 retval_2 PreH37 PreH11 PreH24 PreH13 Hp)).
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_7_pure : atype_unify1_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify1_partial_solve_wit_7_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify1_partial_solve_wit_7_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_8_pure_split_goal_1 : atype_unify1_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply repr_empty__stage1_direct; eauto.
  apply empty_slot__stage1_direct; assumption.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_8_pure_split_goal_2 : atype_unify1_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply direct_capacity__stage1_direct; eauto.
  right; cbn; apply empty_slot__stage1_direct; assumption.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_8_pure : atype_unify1_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify1_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify1_partial_solve_wit_8_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_9_pure_split_goal_1 : atype_unify1_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply repr_nonvar__stage1_direct; eauto.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_9_pure_split_goal_2 : atype_unify1_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply direct_capacity__stage1_direct; eauto.
Qed.

Lemma proof_of_atype_unify1_partial_solve_wit_9_pure : atype_unify1_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_atype_unify1_partial_solve_wit_9_pure_split_goal_1 M0 s tr1 tr2 t1 t2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_atype_unify1_partial_solve_wit_9_pure_split_goal_2 M0 s tr1 tr2 t1 t2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

