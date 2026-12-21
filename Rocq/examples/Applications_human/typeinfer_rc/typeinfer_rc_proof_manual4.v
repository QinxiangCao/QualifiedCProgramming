From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_goal.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_c_program.

Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_proof_manual1.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_proof_manual2.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_proof_manual3.

Lemma proof_of_atype_unify2_return_wit_17_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_2: RcState) (retval_2: Z) (PreH1 : (node_at (rc_publish (M_2) (retval_2)) t1 n )) (PreH2 : (node_at (rc_publish (M_2) (retval_2)) t2 n_2 )) (PreH3 : (node_at (rc_publish (M_2) (retval_2)) t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH4 : (store_type (rc_publish (M_2) (retval_2)) t2 tr2 )) (PreH5 : (store_type (rc_publish (M_2) (retval_2)) t1 tr1 )) (PreH6 : (store_type M_2 retval_2 tr1 )) (PreH7 : (rc_valid (rc_publish (M_2) (retval_2)) )) (PreH8 : (rc_preserves M0 (rc_publish (M_2) (retval_2)) )) (PreH9 : (rc_reservations_same M0 (rc_publish (M_2) (retval_2)) )) (PreH10 : (node_at M_2 t1 n )) (PreH11 : (node_at M_2 t2 n_2 )) (PreH12 : (node_at M_2 t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH13 : (store_type M_2 t2 tr2 )) (PreH14 : (store_type M_2 t1 tr1 )) (PreH15 : (retval_2 = t1)) (PreH16 : (retain_rel M0 t1 M_2 )) (PreH17 : (rc_valid M_2 )) (PreH18 : (rc_preserves M0 M_2 )) (PreH19 : (retval = 0)) (PreH20 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH21 : ((node_a (n_2)) < 100)) (PreH22 : (0 <= (node_a (n_2)))) (PreH23 : (node_at M0 t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH24 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH25 : (tr2 = (TVar ((node_a (n_2)))))) (PreH26 : ((node_tag (n_2)) = 3)) (PreH27 : ((node_tag (n_2)) <= 3)) (PreH28 : (0 <= (node_tag (n_2)))) (PreH29 : (node_at M0 t2 n_2 )) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M0 t1 n )) (PreH34 : (rc_valid M0 )) (PreH35 : (store_type M0 t1 tr1 )) (PreH36 : (store_type M0 t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M0 s t1 t2 )) (PreH40 : (t1 <> t2)) (PreH41 : (retval = 0)),
  (infer_result 2 M0 s t1 t2 0 (rc_publish (M_2) (t1)) (sol_update (s) ((node_a (n_2))) (tr1)) ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply right_infer_success__right_variable; eauto using decode_not_var__right_variable.
Qed.

Lemma proof_of_atype_unify2_return_wit_17_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (M_2: RcState) (retval_2: Z) (PreH1 : (node_at (rc_publish (M_2) (retval_2)) t1 n )) (PreH2 : (node_at (rc_publish (M_2) (retval_2)) t2 n_2 )) (PreH3 : (node_at (rc_publish (M_2) (retval_2)) t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH4 : (store_type (rc_publish (M_2) (retval_2)) t2 tr2 )) (PreH5 : (store_type (rc_publish (M_2) (retval_2)) t1 tr1 )) (PreH6 : (store_type M_2 retval_2 tr1 )) (PreH7 : (rc_valid (rc_publish (M_2) (retval_2)) )) (PreH8 : (rc_preserves M0 (rc_publish (M_2) (retval_2)) )) (PreH9 : (rc_reservations_same M0 (rc_publish (M_2) (retval_2)) )) (PreH10 : (node_at M_2 t1 n )) (PreH11 : (node_at M_2 t2 n_2 )) (PreH12 : (node_at M_2 t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH13 : (store_type M_2 t2 tr2 )) (PreH14 : (store_type M_2 t1 tr1 )) (PreH15 : (retval_2 = t1)) (PreH16 : (retain_rel M0 t1 M_2 )) (PreH17 : (rc_valid M_2 )) (PreH18 : (rc_preserves M0 M_2 )) (PreH19 : (retval = 0)) (PreH20 : (not_occur_final s (node_a (n_2)) tr1 )) (PreH21 : ((node_a (n_2)) < 100)) (PreH22 : (0 <= (node_a (n_2)))) (PreH23 : (node_at M0 t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH24 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH25 : (tr2 = (TVar ((node_a (n_2)))))) (PreH26 : ((node_tag (n_2)) = 3)) (PreH27 : ((node_tag (n_2)) <= 3)) (PreH28 : (0 <= (node_tag (n_2)))) (PreH29 : (node_at M0 t2 n_2 )) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M0 t1 n )) (PreH34 : (rc_valid M0 )) (PreH35 : (store_type M0 t1 tr1 )) (PreH36 : (store_type M0 t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M0 s t1 t2 )) (PreH40 : (t1 <> t2)) (PreH41 : (retval = 0)),
  (unify_rel tr1 tr2 s (sol_update (s) ((node_a (n_2))) (tr1)) ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr2.
  eapply unify_rel_right_var; eauto using decode_not_var__right_variable.
Qed.

Lemma proof_of_atype_unify2_return_wit_17_distinct_nodes : atype_unify2_return_wit_17_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (rc_publish M_post t1) (sol_update s (node_a n_2) tr1).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_17_distinct_nodes_split_goal_1, proof_of_atype_unify2_return_wit_17_distinct_nodes_split_goal_2.
Qed.

Lemma proof_of_atype_unify2_return_wit_18_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M0 t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M0 t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M0 t1 n )) (PreH15 : (rc_valid M0 )) (PreH16 : (store_type M0 t1 tr1 )) (PreH17 : (store_type M0 t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M0 s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval <> 0)),
  (rc_reservations_same M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro; reflexivity.
Qed.

Lemma proof_of_atype_unify2_return_wit_18_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M0 t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M0 t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M0 t1 n )) (PreH15 : (rc_valid M0 )) (PreH16 : (store_type M0 t1 tr1 )) (PreH17 : (store_type M0 t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M0 s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval <> 0)),
  (rc_preserves M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply RCMap.preserves_refl.
Qed.

Lemma proof_of_atype_unify2_return_wit_18_distinct_nodes_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n_2)) < 100)) (PreH3 : (0 <= (node_a (n_2)))) (PreH4 : (node_at M0 t2 (Node (3) ((node_a (n_2))) (0)) )) (PreH5 : (n_2 = (Node (3) ((node_a (n_2))) (0)))) (PreH6 : (tr2 = (TVar ((node_a (n_2)))))) (PreH7 : ((node_tag (n_2)) = 3)) (PreH8 : ((node_tag (n_2)) <= 3)) (PreH9 : (0 <= (node_tag (n_2)))) (PreH10 : (node_at M0 t2 n_2 )) (PreH11 : ((node_tag (n)) <> 3)) (PreH12 : ((node_tag (n)) <= 3)) (PreH13 : (0 <= (node_tag (n)))) (PreH14 : (node_at M0 t1 n )) (PreH15 : (rc_valid M0 )) (PreH16 : (store_type M0 t1 tr1 )) (PreH17 : (store_type M0 t2 tr2 )) (PreH18 : (repr_rel_node s tr1 tr1 )) (PreH19 : (repr_rel_node s tr2 tr2 )) (PreH20 : (rc_capacity 2 M0 s t1 t2 )) (PreH21 : (t1 <> t2)) (PreH22 : (retval <> 0)),
  (infer_result 2 M0 s t1 t2 1 M0 s ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply variable_failure_right__variable_failure; eauto using decoded_nonvariable__stage0_direct.
Qed.

Lemma proof_of_atype_unify2_return_wit_18_distinct_nodes : atype_unify2_return_wit_18_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M0 s.
  split_pure_spatial.
  - sep_apply (proj1 (TypeinferRCFrameCompat.missing_payload_view M0 t2 (Node 3 (node_a n_2) 0) PreH4)).
    pose proof (close_variable_payload__variable_failure M0 t2 (node_a n_2) PreH4) as Hclose.
    simpl eval_addr_expr in Hclose |- *.
    sep_apply_l_atomic Hclose.
    cancel.
  - split_pures; dump_pre_spatial; solve [assumption | reflexivity | congruence | lia | eauto using proof_of_atype_unify2_return_wit_18_distinct_nodes_split_goal_1, proof_of_atype_unify2_return_wit_18_distinct_nodes_split_goal_2, proof_of_atype_unify2_return_wit_18_distinct_nodes_split_goal_3].
Qed.

Lemma proof_of_atype_unify2_return_wit_19_same_node_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_2: RcState) (retval_2: Z) (PreH1 : (node_at (rc_publish (M_2) (retval_2)) t1 n )) (PreH2 : (node_at (rc_publish (M_2) (retval_2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_2) (retval_2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_2) (retval_2)) t1 tr1 )) (PreH5 : (store_type M_2 retval_2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_2) (retval_2)) )) (PreH7 : (rc_preserves M0 (rc_publish (M_2) (retval_2)) )) (PreH8 : (rc_reservations_same M0 (rc_publish (M_2) (retval_2)) )) (PreH9 : (node_at M_2 t1 n )) (PreH10 : (node_at M_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_2 t2 tr2 )) (PreH12 : (store_type M_2 t1 tr1 )) (PreH13 : (retval_2 = t2)) (PreH14 : (retain_rel M0 t2 M_2 )) (PreH15 : (rc_valid M_2 )) (PreH16 : (rc_preserves M0 M_2 )) (PreH17 : (retval = 0)) (PreH18 : (not_occur_final s (node_a (n)) tr2 )) (PreH19 : ((node_a (n)) < 100)) (PreH20 : (0 <= (node_a (n)))) (PreH21 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH22 : (n = (Node (3) ((node_a (n))) (0)))) (PreH23 : (tr1 = (TVar ((node_a (n)))))) (PreH24 : ((node_tag (n)) = 3)) (PreH25 : ((node_tag (n)) <= 3)) (PreH26 : (0 <= (node_tag (n)))) (PreH27 : (node_at M0 t1 n )) (PreH28 : (rc_valid M0 )) (PreH29 : (store_type M0 t1 tr1 )) (PreH30 : (store_type M0 t2 tr2 )) (PreH31 : (repr_rel_node s tr1 tr1 )) (PreH32 : (repr_rel_node s tr2 tr2 )) (PreH33 : (rc_capacity 2 M0 s t1 t2 )) (PreH34 : (t1 = t2)) (PreH35 : (retval = 0)),
  (infer_result 2 M0 s t1 t1 0 (rc_publish (M_2) (t1)) (sol_update (s) ((node_a (n))) (tr2)) ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst t1.
  eapply left_variable_normal__left_variable; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_19_same_node_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_2: RcState) (retval_2: Z) (PreH1 : (node_at (rc_publish (M_2) (retval_2)) t1 n )) (PreH2 : (node_at (rc_publish (M_2) (retval_2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_2) (retval_2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_2) (retval_2)) t1 tr1 )) (PreH5 : (store_type M_2 retval_2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_2) (retval_2)) )) (PreH7 : (rc_preserves M0 (rc_publish (M_2) (retval_2)) )) (PreH8 : (rc_reservations_same M0 (rc_publish (M_2) (retval_2)) )) (PreH9 : (node_at M_2 t1 n )) (PreH10 : (node_at M_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_2 t2 tr2 )) (PreH12 : (store_type M_2 t1 tr1 )) (PreH13 : (retval_2 = t2)) (PreH14 : (retain_rel M0 t2 M_2 )) (PreH15 : (rc_valid M_2 )) (PreH16 : (rc_preserves M0 M_2 )) (PreH17 : (retval = 0)) (PreH18 : (not_occur_final s (node_a (n)) tr2 )) (PreH19 : ((node_a (n)) < 100)) (PreH20 : (0 <= (node_a (n)))) (PreH21 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH22 : (n = (Node (3) ((node_a (n))) (0)))) (PreH23 : (tr1 = (TVar ((node_a (n)))))) (PreH24 : ((node_tag (n)) = 3)) (PreH25 : ((node_tag (n)) <= 3)) (PreH26 : (0 <= (node_tag (n)))) (PreH27 : (node_at M0 t1 n )) (PreH28 : (rc_valid M0 )) (PreH29 : (store_type M0 t1 tr1 )) (PreH30 : (store_type M0 t2 tr2 )) (PreH31 : (repr_rel_node s tr1 tr1 )) (PreH32 : (repr_rel_node s tr2 tr2 )) (PreH33 : (rc_capacity 2 M0 s t1 t2 )) (PreH34 : (t1 = t2)) (PreH35 : (retval = 0)),
  (unify_rel tr1 tr2 s (sol_update (s) ((node_a (n))) (tr2)) ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr1.
  eapply unify_rel_left_var; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_19_same_node : atype_unify2_return_wit_19_same_node.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (rc_publish M_post t2) (sol_update s (node_a n) tr2).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_19_same_node_split_goal_1, proof_of_atype_unify2_return_wit_19_same_node_split_goal_2.
    rewrite <- PreH33; eapply left_variable_normal__left_variable; eauto.
    + rewrite PreH33; exact PreH29.
    + rewrite PreH33; exact PreH13.
Qed.

Lemma proof_of_atype_unify2_return_wit_20_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_2: RcState) (retval_2: Z) (PreH1 : (node_at (rc_publish (M_2) (retval_2)) t1 n )) (PreH2 : (node_at (rc_publish (M_2) (retval_2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_2) (retval_2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_2) (retval_2)) t1 tr1 )) (PreH5 : (store_type M_2 retval_2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_2) (retval_2)) )) (PreH7 : (rc_preserves M0 (rc_publish (M_2) (retval_2)) )) (PreH8 : (rc_reservations_same M0 (rc_publish (M_2) (retval_2)) )) (PreH9 : (node_at M_2 t1 n )) (PreH10 : (node_at M_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_2 t2 tr2 )) (PreH12 : (store_type M_2 t1 tr1 )) (PreH13 : (retval_2 = t2)) (PreH14 : (retain_rel M0 t2 M_2 )) (PreH15 : (rc_valid M_2 )) (PreH16 : (rc_preserves M0 M_2 )) (PreH17 : (retval = 0)) (PreH18 : (not_occur_final s (node_a (n)) tr2 )) (PreH19 : ((node_a (n)) < 100)) (PreH20 : (0 <= (node_a (n)))) (PreH21 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH22 : (n = (Node (3) ((node_a (n))) (0)))) (PreH23 : (tr1 = (TVar ((node_a (n)))))) (PreH24 : ((node_tag (n)) = 3)) (PreH25 : ((node_tag (n)) <= 3)) (PreH26 : (0 <= (node_tag (n)))) (PreH27 : (node_at M0 t1 n )) (PreH28 : (rc_valid M0 )) (PreH29 : (store_type M0 t1 tr1 )) (PreH30 : (store_type M0 t2 tr2 )) (PreH31 : (repr_rel_node s tr1 tr1 )) (PreH32 : (repr_rel_node s tr2 tr2 )) (PreH33 : (rc_capacity 2 M0 s t1 t2 )) (PreH34 : (t1 <> t2)) (PreH35 : (retval = 0)),
  (infer_result 2 M0 s t1 t2 0 (rc_publish (M_2) (t2)) (sol_update (s) ((node_a (n))) (tr2)) ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply left_variable_normal__left_variable; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_20_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (M_2: RcState) (retval_2: Z) (PreH1 : (node_at (rc_publish (M_2) (retval_2)) t1 n )) (PreH2 : (node_at (rc_publish (M_2) (retval_2)) t1 (Node (3) ((node_a (n))) (0)) )) (PreH3 : (store_type (rc_publish (M_2) (retval_2)) t2 tr2 )) (PreH4 : (store_type (rc_publish (M_2) (retval_2)) t1 tr1 )) (PreH5 : (store_type M_2 retval_2 tr2 )) (PreH6 : (rc_valid (rc_publish (M_2) (retval_2)) )) (PreH7 : (rc_preserves M0 (rc_publish (M_2) (retval_2)) )) (PreH8 : (rc_reservations_same M0 (rc_publish (M_2) (retval_2)) )) (PreH9 : (node_at M_2 t1 n )) (PreH10 : (node_at M_2 t1 (Node (3) ((node_a (n))) (0)) )) (PreH11 : (store_type M_2 t2 tr2 )) (PreH12 : (store_type M_2 t1 tr1 )) (PreH13 : (retval_2 = t2)) (PreH14 : (retain_rel M0 t2 M_2 )) (PreH15 : (rc_valid M_2 )) (PreH16 : (rc_preserves M0 M_2 )) (PreH17 : (retval = 0)) (PreH18 : (not_occur_final s (node_a (n)) tr2 )) (PreH19 : ((node_a (n)) < 100)) (PreH20 : (0 <= (node_a (n)))) (PreH21 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH22 : (n = (Node (3) ((node_a (n))) (0)))) (PreH23 : (tr1 = (TVar ((node_a (n)))))) (PreH24 : ((node_tag (n)) = 3)) (PreH25 : ((node_tag (n)) <= 3)) (PreH26 : (0 <= (node_tag (n)))) (PreH27 : (node_at M0 t1 n )) (PreH28 : (rc_valid M0 )) (PreH29 : (store_type M0 t1 tr1 )) (PreH30 : (store_type M0 t2 tr2 )) (PreH31 : (repr_rel_node s tr1 tr1 )) (PreH32 : (repr_rel_node s tr2 tr2 )) (PreH33 : (rc_capacity 2 M0 s t1 t2 )) (PreH34 : (t1 <> t2)) (PreH35 : (retval = 0)),
  (unify_rel tr1 tr2 s (sol_update (s) ((node_a (n))) (tr2)) ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr1.
  eapply unify_rel_left_var; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_20_distinct_nodes : atype_unify2_return_wit_20_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (rc_publish M_post t2) (sol_update s (node_a n) tr2).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_20_distinct_nodes_split_goal_1, proof_of_atype_unify2_return_wit_20_distinct_nodes_split_goal_2.
Qed.

Lemma proof_of_atype_unify2_return_wit_21_same_node_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M0 t1 n )) (PreH11 : (rc_valid M0 )) (PreH12 : (store_type M0 t1 tr1 )) (PreH13 : (store_type M0 t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M0 s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval <> 0)),
  (rc_reservations_same M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro; reflexivity.
Qed.

Lemma proof_of_atype_unify2_return_wit_21_same_node_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M0 t1 n )) (PreH11 : (rc_valid M0 )) (PreH12 : (store_type M0 t1 tr1 )) (PreH13 : (store_type M0 t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M0 s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval <> 0)),
  (rc_preserves M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply RCMap.preserves_refl.
Qed.

Lemma proof_of_atype_unify2_return_wit_21_same_node_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M0 t1 n )) (PreH11 : (rc_valid M0 )) (PreH12 : (store_type M0 t1 tr1 )) (PreH13 : (store_type M0 t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M0 s t1 t2 )) (PreH17 : (t1 = t2)) (PreH18 : (retval <> 0)),
  (infer_result 2 M0 s t1 t1 1 M0 s ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst t1.
  eapply variable_failure_left__variable_failure; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_21_same_node : atype_unify2_return_wit_21_same_node.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M0 s.
  split_pure_spatial.
  - sep_apply (proj1 (TypeinferRCFrameCompat.missing_payload_view M0 t1 (Node 3 (node_a n) 0) PreH4)).
    pose proof (close_variable_payload__variable_failure M0 t1 (node_a n) PreH4) as Hclose.
    simpl eval_addr_expr in Hclose |- *.
    sep_apply_l_atomic Hclose.
    cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_21_same_node_split_goal_1, proof_of_atype_unify2_return_wit_21_same_node_split_goal_2, proof_of_atype_unify2_return_wit_21_same_node_split_goal_3.
    lia.
    rewrite <- PreH17; exact (@proof_of_atype_unify2_return_wit_21_same_node_split_goal_3 tr2 tr1 s M0 t1 t2 n retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
Qed.

Lemma proof_of_atype_unify2_return_wit_22_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M0 t1 n )) (PreH11 : (rc_valid M0 )) (PreH12 : (store_type M0 t1 tr1 )) (PreH13 : (store_type M0 t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M0 s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval <> 0)),
  (rc_reservations_same M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro; reflexivity.
Qed.

Lemma proof_of_atype_unify2_return_wit_22_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M0 t1 n )) (PreH11 : (rc_valid M0 )) (PreH12 : (store_type M0 t1 tr1 )) (PreH13 : (store_type M0 t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M0 s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval <> 0)),
  (rc_preserves M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply RCMap.preserves_refl.
Qed.

Lemma proof_of_atype_unify2_return_wit_22_distinct_nodes_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : ((node_a (n)) < 100)) (PreH3 : (0 <= (node_a (n)))) (PreH4 : (node_at M0 t1 (Node (3) ((node_a (n))) (0)) )) (PreH5 : (n = (Node (3) ((node_a (n))) (0)))) (PreH6 : (tr1 = (TVar ((node_a (n)))))) (PreH7 : ((node_tag (n)) = 3)) (PreH8 : ((node_tag (n)) <= 3)) (PreH9 : (0 <= (node_tag (n)))) (PreH10 : (node_at M0 t1 n )) (PreH11 : (rc_valid M0 )) (PreH12 : (store_type M0 t1 tr1 )) (PreH13 : (store_type M0 t2 tr2 )) (PreH14 : (repr_rel_node s tr1 tr1 )) (PreH15 : (repr_rel_node s tr2 tr2 )) (PreH16 : (rc_capacity 2 M0 s t1 t2 )) (PreH17 : (t1 <> t2)) (PreH18 : (retval <> 0)),
  (infer_result 2 M0 s t1 t2 1 M0 s ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply variable_failure_left__variable_failure; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_22_distinct_nodes : atype_unify2_return_wit_22_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M0 s.
  split_pure_spatial.
  - sep_apply (proj1 (TypeinferRCFrameCompat.missing_payload_view M0 t1 (Node 3 (node_a n) 0) PreH4)).
    pose proof (close_variable_payload__variable_failure M0 t1 (node_a n) PreH4) as Hclose.
    simpl eval_addr_expr in Hclose |- *.
    sep_apply_l_atomic Hclose.
    cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_22_distinct_nodes_split_goal_1, proof_of_atype_unify2_return_wit_22_distinct_nodes_split_goal_2, proof_of_atype_unify2_return_wit_22_distinct_nodes_split_goal_3.
    lia.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_7_same_node_pure_split_goal_1 : atype_unify2_partial_solve_wit_7_same_node_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (live_preserved_node__binary_checkpoints _ _ _ PreH16 PreH15).
  lia.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_7_same_node_pure_split_goal_2 : atype_unify2_partial_solve_wit_7_same_node_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH22.
  unfold rc_count.
  eapply left_retain_capacity__left_variable; eauto.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_7_same_node_pure : atype_unify2_partial_solve_wit_7_same_node_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_7_same_node_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_7_same_node_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_8_distinct_nodes_pure_split_goal_1 : atype_unify2_partial_solve_wit_8_distinct_nodes_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_node__right_variable _ _ _ PreH18) as [nd Hnd].
  pose proof (live_preserved_node__binary_checkpoints _ _ _ PreH16 Hnd).
  lia.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_8_distinct_nodes_pure_split_goal_2 : atype_unify2_partial_solve_wit_8_distinct_nodes_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold rc_count.
  eapply left_retain_capacity__left_variable; eauto.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_8_distinct_nodes_pure : atype_unify2_partial_solve_wit_8_distinct_nodes_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_8_distinct_nodes_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_8_distinct_nodes_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_9_same_node_pure_split_goal_1 : atype_unify2_partial_solve_wit_9_same_node_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH18 in PreH26.
  pose proof (repr_self_empty__right_variable _ _ PreH26) as Hempty.
  cbn [node_a]. unfold solution_at; intros old Hbad; rewrite Hempty in Hbad; discriminate.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_9_same_node_pure_split_goal_2 : atype_unify2_partial_solve_wit_9_same_node_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH29.
  rewrite (retain_eq__right_variable _ _ _ PreH9).
  apply Z.lt_gt.
  apply retained_reserved__right_variable; [exact PreH23|].
  eapply live_nonzero__right_variable; eauto.
  rewrite <- PreH29; exact PreH22.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_9_same_node_pure : atype_unify2_partial_solve_wit_9_same_node_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_9_same_node_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_9_same_node_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_10_distinct_nodes_pure_split_goal_1 : atype_unify2_partial_solve_wit_10_distinct_nodes_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH18 in PreH26.
  pose proof (repr_self_empty__right_variable _ _ PreH26) as Hempty.
  cbn [node_a]. unfold solution_at; intros old Hbad; rewrite Hempty in Hbad; discriminate.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_10_distinct_nodes_pure_split_goal_2 : atype_unify2_partial_solve_wit_10_distinct_nodes_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  destruct (decode_node__right_variable _ _ _ PreH25) as [nd Hnd].
  rewrite (retain_eq__right_variable _ _ _ PreH9).
  apply Z.lt_gt.
  apply retained_reserved__right_variable; [exact PreH23|].
  eapply live_nonzero__right_variable; [exact PreH23|exact Hnd].
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_10_distinct_nodes_pure : atype_unify2_partial_solve_wit_10_distinct_nodes_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_10_distinct_nodes_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_10_distinct_nodes_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_15_distinct_nodes_pure_split_goal_1 : atype_unify2_partial_solve_wit_15_distinct_nodes_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (live_preserved_node__binary_checkpoints _ _ _ PreH20 PreH19).
  lia.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_15_distinct_nodes_pure_split_goal_2 : atype_unify2_partial_solve_wit_15_distinct_nodes_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hnv : not_var tr1) by (eapply decode_not_var__right_variable; eauto).
  unfold rc_count.
  eapply right_retain_capacity__right_variable; eauto.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_15_distinct_nodes_pure : atype_unify2_partial_solve_wit_15_distinct_nodes_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_15_distinct_nodes_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_15_distinct_nodes_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_16_distinct_nodes_pure_split_goal_1 : atype_unify2_partial_solve_wit_16_distinct_nodes_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH19 in PreH32.
  pose proof (repr_self_empty__right_variable _ _ PreH32) as Hempty.
  cbn [node_a]. unfold solution_at; intros old Hbad; rewrite Hempty in Hbad; discriminate.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_16_distinct_nodes_pure_split_goal_2 : atype_unify2_partial_solve_wit_16_distinct_nodes_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (retain_eq__right_variable _ _ _ PreH10).
  apply Z.lt_gt.
  apply retained_reserved__right_variable; [exact PreH28|].
  eapply live_nonzero__right_variable; [exact PreH28|exact PreH27].
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_16_distinct_nodes_pure : atype_unify2_partial_solve_wit_16_distinct_nodes_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_16_distinct_nodes_pure_split_goal_1.
  - Goal_apply proof_of_atype_unify2_partial_solve_wit_16_distinct_nodes_pure_split_goal_2.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_24_distinct_nodes_pure_split_goal_1 : atype_unify2_partial_solve_wit_24_distinct_nodes_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply binary_first_capacity__binary_first_call with (p := t1) (q := t2); eauto.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_24_distinct_nodes_pure : atype_unify2_partial_solve_wit_24_distinct_nodes_pure.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_atype_unify2_partial_solve_wit_24_distinct_nodes_pure_split_goal_1 M0 s tr1 tr2 t1 t2 n n_2 a b a_2 b_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_25_same_node_pure_split_goal_1 : atype_unify2_partial_solve_wit_25_same_node_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst t1.
  eapply binary_first_capacity__binary_first_call with (p := t2) (q := t2); eauto.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_25_same_node_pure : atype_unify2_partial_solve_wit_25_same_node_pure.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_atype_unify2_partial_solve_wit_25_same_node_pure_split_goal_1 M0 s tr1 tr2 t1 t2 n a b PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_30_distinct_nodes_pure_split_goal_1 : atype_unify2_partial_solve_wit_30_distinct_nodes_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  eapply binary_second_capacity__binary_second_call with (M := M0) (s := s) (p := t1) (q := t2); eauto.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_30_distinct_nodes_pure : atype_unify2_partial_solve_wit_30_distinct_nodes_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_partial_solve_wit_30_distinct_nodes_pure_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_31_same_node_pure_split_goal_1 : atype_unify2_partial_solve_wit_31_same_node_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval t1.
  eapply binary_second_capacity__binary_second_call with (M := M0) (s := s) (p := t2) (q := t2); eauto.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_31_same_node_pure : atype_unify2_partial_solve_wit_31_same_node_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_partial_solve_wit_31_same_node_pure_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_36_same_node_pure_split_goal_1 : atype_unify2_partial_solve_wit_36_same_node_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst t2.
  eapply binary_first_capacity__binary_first_call with (M := M0) (s := s) (p := t1) (q := t1);
    [eassumption | eassumption | reflexivity | auto | eassumption].
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_36_same_node_pure : atype_unify2_partial_solve_wit_36_same_node_pure.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_atype_unify2_partial_solve_wit_36_same_node_pure_split_goal_1 M0 s tr1 tr2 t1 t2 n a b PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_37_distinct_nodes_pure_split_goal_1 : atype_unify2_partial_solve_wit_37_distinct_nodes_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply binary_first_capacity__binary_first_call with (M := M0) (s := s) (p := t1) (q := t2);
    [eassumption | eassumption | eassumption | auto | eassumption].
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_37_distinct_nodes_pure : atype_unify2_partial_solve_wit_37_distinct_nodes_pure.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_atype_unify2_partial_solve_wit_37_distinct_nodes_pure_split_goal_1 M0 s tr1 tr2 t1 t2 n n_2 a b a_2 b_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_42_same_node_pure_split_goal_1 : atype_unify2_partial_solve_wit_42_same_node_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst t2.
  subst retval.
  eapply binary_second_capacity__binary_second_call with (M := M0) (s := s) (p := t1) (q := t1);
    [eassumption | eassumption | reflexivity | auto | eassumption | eassumption].
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_42_same_node_pure : atype_unify2_partial_solve_wit_42_same_node_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_partial_solve_wit_42_same_node_pure_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_43_distinct_nodes_pure_split_goal_1 : atype_unify2_partial_solve_wit_43_distinct_nodes_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst retval.
  eapply binary_second_capacity__binary_second_call with (M := M0) (s := s) (p := t1) (q := t2);
    [eassumption | eassumption | eassumption | auto | eassumption | eassumption].
Qed.

Lemma proof_of_atype_unify2_partial_solve_wit_43_distinct_nodes_pure : atype_unify2_partial_solve_wit_43_distinct_nodes_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_partial_solve_wit_43_distinct_nodes_pure_split_goal_1.
Qed.

Lemma proof_of_atype_unify_verify_entail_final : atype_unify_verify_entail_final.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M0 raw tr1 tr2.
  split_pure_spatial.
  - cancel (store_world M0).
    cancel (store_solution M0 ( &( "res" ) ) raw).
    Intros_r r.
    apply_sepcon_adjoint.
    Split.
    + Intros Mpost rawpost.
      assert (Hmath : r = 0 -> forall left_tree right_tree,
        store_type M0 t1 left_tree /\ store_type M0 t2 right_tree ->
        unify_rel left_tree right_tree raw rawpost).
      { intros _ a b [Ha Hb].
        assert (Ha' : a = tr1) by (eapply decode_type_unique; eauto).
        assert (Hb' : b = tr2) by (eapply decode_type_unique; eauto).
        subst a b; assumption. }
      sep_apply (same_return_final_bridge__final_compression
        M0 Mpost t1 t2 tr1 tr2 raw
        s_pre rawpost ( &( "res" ) ) r
        ltac:(assumption) ltac:(assumption) ltac:(assumption)
        ltac:(assumption) ltac:(assumption) ltac:(assumption)
        ltac:(assumption) Hmath).
      Split.
      * Intros sc. Left. Exists sc Mpost.
        split_pure_spatial.
        -- cancel.
        -- repeat split_pures; dump_pre_spatial; tauto.
      * Intros. Right. Exists rawpost Mpost.
        split_pure_spatial.
        -- cancel.
        -- repeat split_pures; dump_pre_spatial; tauto.
    + Intros Mpost rawpost.
      assert (Hmath : r = 0 -> forall left_tree right_tree,
        store_type M0 t1 left_tree /\ store_type M0 t2 right_tree ->
        unify_rel left_tree right_tree raw rawpost).
      { intros Hr; exfalso; lia. }
      sep_apply (same_return_final_bridge__final_compression
        M0 Mpost t1 t2 tr1 tr2 raw
        s_pre rawpost ( &( "res" ) ) r
        ltac:(assumption) ltac:(assumption) ltac:(assumption)
        ltac:(assumption) ltac:(assumption) ltac:(assumption)
        ltac:(assumption) Hmath).
      Split.
      * Intros sc. Left. Exists sc Mpost.
        split_pure_spatial.
        -- cancel.
        -- repeat split_pures; dump_pre_spatial; tauto.
      * Intros. Right. Exists rawpost Mpost.
        split_pure_spatial.
        -- cancel.
        -- repeat split_pures; dump_pre_spatial; tauto.
  - repeat split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_copy_atype_nonnull_entail_open_var : copy_atype_nonnull_entail_open_var.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (positive_old_node__world_reopen M0 t H ltac:(lia))
    as [n Hn].
  assert (Ht : t <> 0)
    by (eapply live_nonzero__right_variable; eauto).
  sep_apply (proj1 (TypeinferRCFrameCompat.missing_payload_view
    M0 p (Node 3 v 0) H2)).
  pose proof (var_world_close__copy_update M0 p v H2) as Hclose.
  simpl eval_addr_expr in Hclose |- *.
  sep_apply_l_atomic Hclose.
  Exists M0.
  match goal with |- _ |-- ?Pre ** _ =>
    assert (Hpre : store_world M0 |-- Pre)
  end.
  { split_pure_spatial; [cancel|split_pures; dump_pre_spatial; assumption]. }
  rewrite <- Hpre.
  cancel (store_world M0).
  Intros_r retval.
  apply derivable1_wand_sepcon_adjoint.
  Intros M_post.
  Exists M_post.
  assert (Hpostnode : node_at M_post p (Node 3 v 0)).
  { destruct H6 as [Hnodes Hroots]. apply Hnodes. exact H2. }
  rewrite (TypeinferRCFrameCompat.missing_payload_view
    M_post p (Node 3 v 0) Hpostnode).
  split_pure_spatial.
  - apply var_world_open__copy_update. exact Hpostnode.
  - split_pures; dump_pre_spatial; assumption.
Qed.

