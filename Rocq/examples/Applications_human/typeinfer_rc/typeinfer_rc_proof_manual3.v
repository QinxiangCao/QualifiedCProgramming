From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_goal.
From SimpleC.EE.Applications_human.typeinfer_rc Require Import typeinfer_rc_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_lib.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_proof_manual1.
Require Import SimpleC.EE.Applications_human.typeinfer_rc.typeinfer_rc_proof_manual2.

Lemma proof_of_atype_unify2_entail_wit_1_1_same_node_split_goal_1 : atype_unify2_entail_wit_1_1_same_node_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify2_entail_wit_1_1_same_node : atype_unify2_entail_wit_1_1_same_node.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_entail_wit_1_1_same_node_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_entail_wit_1_3_distinct_nodes_split_goal_1 : atype_unify2_entail_wit_1_3_distinct_nodes_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify2_entail_wit_1_3_distinct_nodes : atype_unify2_entail_wit_1_3_distinct_nodes.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_entail_wit_1_3_distinct_nodes_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_entail_wit_2_2_same_node_split_goal_1 : atype_unify2_entail_wit_2_2_same_node_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify2_entail_wit_2_2_same_node : atype_unify2_entail_wit_2_2_same_node.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_entail_wit_2_2_same_node_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_entail_wit_2_4_distinct_nodes_split_goal_1 : atype_unify2_entail_wit_2_4_distinct_nodes_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify2_entail_wit_2_4_distinct_nodes : atype_unify2_entail_wit_2_4_distinct_nodes.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_entail_wit_2_4_distinct_nodes_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_entail_wit_3_1_distinct_nodes_split_goal_1 : atype_unify2_entail_wit_3_1_distinct_nodes_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify2_entail_wit_3_1_distinct_nodes : atype_unify2_entail_wit_3_1_distinct_nodes.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_entail_wit_3_1_distinct_nodes_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_entail_wit_4_2_distinct_nodes_split_goal_1 : atype_unify2_entail_wit_4_2_distinct_nodes_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_atype_unify2_entail_wit_4_2_distinct_nodes : atype_unify2_entail_wit_4_2_distinct_nodes.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_entail_wit_4_2_distinct_nodes_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_return_wit_1_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_a (n)) <> (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M0 t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M0 t1 n )) (PreH14 : (rc_valid M0 )) (PreH15 : (store_type M0 t1 tr1 )) (PreH16 : (store_type M0 t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M0 s t1 t2 )) (PreH20 : (t1 <> t2)),
  (rc_reservations_same M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro; reflexivity.
Qed.

Lemma proof_of_atype_unify2_return_wit_1_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_a (n)) <> (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M0 t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M0 t1 n )) (PreH14 : (rc_valid M0 )) (PreH15 : (store_type M0 t1 tr1 )) (PreH16 : (store_type M0 t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M0 s t1 t2 )) (PreH20 : (t1 <> t2)),
  (rc_preserves M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply RCMap.preserves_refl.
Qed.

Lemma proof_of_atype_unify2_return_wit_1_distinct_nodes_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_a (n)) <> (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M0 t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M0 t1 n )) (PreH14 : (rc_valid M0 )) (PreH15 : (store_type M0 t1 tr1 )) (PreH16 : (store_type M0 t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M0 s t1 t2 )) (PreH20 : (t1 <> t2)),
  (infer_result 2 M0 s t1 t2 2 M0 s ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- infer_result 2 ?m ?ss ?p ?q _ ?m ?ss =>
    pose proof (atom_normal__atom_and_mismatch m ss p q n n_2 PreH13 PreH9 PreH2 ltac:(lia)) as Hatom end.
  destruct (Z.eq_dec (node_a n) (node_a n_2)); [contradiction|exact Hatom].
Qed.

Lemma proof_of_atype_unify2_return_wit_1_distinct_nodes : atype_unify2_return_wit_1_distinct_nodes.
Proof.
  unfold atype_unify2_return_wit_1_distinct_nodes. right.
  intros M0 s tr1 tr2 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20.
  pose proof (@proof_of_atype_unify2_return_wit_1_distinct_nodes_split_goal_1 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hpart0.
  pose proof (@proof_of_atype_unify2_return_wit_1_distinct_nodes_split_goal_2 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hpart1.
  pose proof (@proof_of_atype_unify2_return_wit_1_distinct_nodes_split_goal_3 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hpart2.
  Exists s.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [assumption | reflexivity | congruence | lia].
Qed.

Lemma proof_of_atype_unify2_return_wit_2_same_node_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (PreH1 : ((node_tag (n)) = 0)) (PreH2 : ((node_tag (n)) <> 2)) (PreH3 : ((node_tag (n)) <> 1)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <= 3)) (PreH7 : (0 <= (node_tag (n)))) (PreH8 : (node_at M0 t1 n )) (PreH9 : (rc_valid M0 )) (PreH10 : (store_type M0 t1 tr1 )) (PreH11 : (store_type M0 t2 tr2 )) (PreH12 : (repr_rel_node s tr1 tr1 )) (PreH13 : (repr_rel_node s tr2 tr2 )) (PreH14 : (rc_capacity 2 M0 s t1 t2 )) (PreH15 : (t1 = t2)),
  (rc_reservations_same M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro; reflexivity.
Qed.

Lemma proof_of_atype_unify2_return_wit_2_same_node_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (PreH1 : ((node_tag (n)) = 0)) (PreH2 : ((node_tag (n)) <> 2)) (PreH3 : ((node_tag (n)) <> 1)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <= 3)) (PreH7 : (0 <= (node_tag (n)))) (PreH8 : (node_at M0 t1 n )) (PreH9 : (rc_valid M0 )) (PreH10 : (store_type M0 t1 tr1 )) (PreH11 : (store_type M0 t2 tr2 )) (PreH12 : (repr_rel_node s tr1 tr1 )) (PreH13 : (repr_rel_node s tr2 tr2 )) (PreH14 : (rc_capacity 2 M0 s t1 t2 )) (PreH15 : (t1 = t2)),
  (rc_preserves M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply RCMap.preserves_refl.
Qed.

Lemma proof_of_atype_unify2_return_wit_2_same_node_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (PreH1 : ((node_tag (n)) = 0)) (PreH2 : ((node_tag (n)) <> 2)) (PreH3 : ((node_tag (n)) <> 1)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <= 3)) (PreH7 : (0 <= (node_tag (n)))) (PreH8 : (node_at M0 t1 n )) (PreH9 : (rc_valid M0 )) (PreH10 : (store_type M0 t1 tr1 )) (PreH11 : (store_type M0 t2 tr2 )) (PreH12 : (repr_rel_node s tr1 tr1 )) (PreH13 : (repr_rel_node s tr2 tr2 )) (PreH14 : (rc_capacity 2 M0 s t1 t2 )) (PreH15 : (t1 = t2)),
  (infer_result 2 M0 s t1 t1 0 M0 s ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst t1.
  match goal with |- infer_result 2 ?m ?ss ?p ?p 0 ?m ?ss =>
    pose proof (atom_normal__atom_and_mismatch m ss p p n n PreH8 PreH8 PreH1 PreH1) as Hatom end.
  destruct (Z.eq_dec (node_a n) (node_a n)); [exact Hatom|contradiction].
Qed.

Lemma proof_of_atype_unify2_return_wit_2_same_node_split_goal_4 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (PreH1 : ((node_tag (n)) = 0)) (PreH2 : ((node_tag (n)) <> 2)) (PreH3 : ((node_tag (n)) <> 1)) (PreH4 : ((node_tag (n)) <> 3)) (PreH5 : ((node_tag (n)) <> 3)) (PreH6 : ((node_tag (n)) <= 3)) (PreH7 : (0 <= (node_tag (n)))) (PreH8 : (node_at M0 t1 n )) (PreH9 : (rc_valid M0 )) (PreH10 : (store_type M0 t1 tr1 )) (PreH11 : (store_type M0 t2 tr2 )) (PreH12 : (repr_rel_node s tr1 tr1 )) (PreH13 : (repr_rel_node s tr2 tr2 )) (PreH14 : (rc_capacity 2 M0 s t1 t2 )) (PreH15 : (t1 = t2)),
  (unify_rel tr1 tr2 s s ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst t1.
  assert (E1 : tr1 = TAtom (node_a n)) by (eapply decode_atom__atom_and_mismatch; eauto).
  assert (E2 : tr2 = TAtom (node_a n)) by (eapply decode_atom__atom_and_mismatch; eauto).
  eapply unify_rel_atom with (n := node_a n); rewrite <- E1 in *; congruence.
Qed.

Lemma proof_of_atype_unify2_return_wit_2_same_node : atype_unify2_return_wit_2_same_node.
Proof.
  unfold atype_unify2_return_wit_2_same_node. right.
  intros M0 s tr1 tr2 t1 t2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15.
  pose proof (@proof_of_atype_unify2_return_wit_2_same_node_split_goal_1 tr2 tr1 s M0 t1 t2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hpart0.
  pose proof (@proof_of_atype_unify2_return_wit_2_same_node_split_goal_2 tr2 tr1 s M0 t1 t2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hpart1.
  pose proof (@proof_of_atype_unify2_return_wit_2_same_node_split_goal_3 tr2 tr1 s M0 t1 t2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hpart2.
  pose proof (@proof_of_atype_unify2_return_wit_2_same_node_split_goal_4 tr2 tr1 s M0 t1 t2 n PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hpart3.
  Exists s.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [assumption | reflexivity | congruence | lia].
Qed.

Lemma proof_of_atype_unify2_return_wit_3_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_a (n)) = (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M0 t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M0 t1 n )) (PreH14 : (rc_valid M0 )) (PreH15 : (store_type M0 t1 tr1 )) (PreH16 : (store_type M0 t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M0 s t1 t2 )) (PreH20 : (t1 <> t2)),
  (rc_reservations_same M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro; reflexivity.
Qed.

Lemma proof_of_atype_unify2_return_wit_3_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_a (n)) = (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M0 t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M0 t1 n )) (PreH14 : (rc_valid M0 )) (PreH15 : (store_type M0 t1 tr1 )) (PreH16 : (store_type M0 t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M0 s t1 t2 )) (PreH20 : (t1 <> t2)),
  (rc_preserves M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply RCMap.preserves_refl.
Qed.

Lemma proof_of_atype_unify2_return_wit_3_distinct_nodes_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_a (n)) = (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M0 t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M0 t1 n )) (PreH14 : (rc_valid M0 )) (PreH15 : (store_type M0 t1 tr1 )) (PreH16 : (store_type M0 t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M0 s t1 t2 )) (PreH20 : (t1 <> t2)),
  (infer_result 2 M0 s t1 t2 0 M0 s ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- infer_result 2 ?m ?ss ?p ?q _ ?m ?ss =>
    pose proof (atom_normal__atom_and_mismatch m ss p q n n_2 PreH13 PreH9 PreH2 ltac:(lia)) as Hatom end.
  destruct (Z.eq_dec (node_a n) (node_a n_2)); [exact Hatom|contradiction].
Qed.

Lemma proof_of_atype_unify2_return_wit_3_distinct_nodes_split_goal_4 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_a (n)) = (node_a (n_2)))) (PreH2 : ((node_tag (n)) = 0)) (PreH3 : ((node_tag (n)) <> 2)) (PreH4 : ((node_tag (n)) <> 1)) (PreH5 : ((node_tag (n)) = (node_tag (n_2)))) (PreH6 : ((node_tag (n_2)) <> 3)) (PreH7 : ((node_tag (n_2)) <= 3)) (PreH8 : (0 <= (node_tag (n_2)))) (PreH9 : (node_at M0 t2 n_2 )) (PreH10 : ((node_tag (n)) <> 3)) (PreH11 : ((node_tag (n)) <= 3)) (PreH12 : (0 <= (node_tag (n)))) (PreH13 : (node_at M0 t1 n )) (PreH14 : (rc_valid M0 )) (PreH15 : (store_type M0 t1 tr1 )) (PreH16 : (store_type M0 t2 tr2 )) (PreH17 : (repr_rel_node s tr1 tr1 )) (PreH18 : (repr_rel_node s tr2 tr2 )) (PreH19 : (rc_capacity 2 M0 s t1 t2 )) (PreH20 : (t1 <> t2)),
  (unify_rel tr1 tr2 s s ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (E1 : tr1 = TAtom (node_a n)) by (eapply decode_atom__atom_and_mismatch; eauto).
  assert (E2 : tr2 = TAtom (node_a n_2)) by (eapply decode_atom__atom_and_mismatch; eauto; lia).
  eapply unify_rel_atom with (n := node_a n); rewrite <- E1, <- PreH1 in *; congruence.
Qed.

Lemma proof_of_atype_unify2_return_wit_3_distinct_nodes : atype_unify2_return_wit_3_distinct_nodes.
Proof.
  unfold atype_unify2_return_wit_3_distinct_nodes. right.
  intros M0 s tr1 tr2 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20.
  pose proof (@proof_of_atype_unify2_return_wit_3_distinct_nodes_split_goal_1 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hpart0.
  pose proof (@proof_of_atype_unify2_return_wit_3_distinct_nodes_split_goal_2 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hpart1.
  pose proof (@proof_of_atype_unify2_return_wit_3_distinct_nodes_split_goal_3 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hpart2.
  pose proof (@proof_of_atype_unify2_return_wit_3_distinct_nodes_split_goal_4 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20) as Hpart3.
  Exists s.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [assumption | reflexivity | congruence | lia].
Qed.

Lemma proof_of_atype_unify2_return_wit_4_same_node_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel tr1_3 tr1_3 s_2 s_post )) (PreH8 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M_2 M_post )) (PreH11 : (rc_reservations_same M_2 M_post )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_2 t1 n )) (PreH14 : (store_type M_2 t2 tr2 )) (PreH15 : (store_type M_2 t1 tr1 )) (PreH16 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH17 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH20 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH21 : (rc_valid M_2 )) (PreH22 : (rc_preserves M0 M_2 )) (PreH23 : (rc_reservations_same M0 M_2 )) (PreH24 : (store_type M0 (node_b (n)) tr1_3 )) (PreH25 : (store_type M0 (node_a (n)) tr1_2 )) (PreH26 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH27 : ((node_tag (n)) = 2)) (PreH28 : ((node_tag (n)) <> 1)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M0 t1 n )) (PreH34 : (rc_valid M0 )) (PreH35 : (store_type M0 t1 tr1 )) (PreH36 : (store_type M0 t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M0 s t1 t2 )) (PreH40 : (t1 = t2)),
  (rc_reservations_same M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold rc_reservations_same in *.
  intro p; etransitivity; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_4_same_node_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel tr1_3 tr1_3 s_2 s_post )) (PreH8 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M_2 M_post )) (PreH11 : (rc_reservations_same M_2 M_post )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_2 t1 n )) (PreH14 : (store_type M_2 t2 tr2 )) (PreH15 : (store_type M_2 t1 tr1 )) (PreH16 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH17 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH20 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH21 : (rc_valid M_2 )) (PreH22 : (rc_preserves M0 M_2 )) (PreH23 : (rc_reservations_same M0 M_2 )) (PreH24 : (store_type M0 (node_b (n)) tr1_3 )) (PreH25 : (store_type M0 (node_a (n)) tr1_2 )) (PreH26 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH27 : ((node_tag (n)) = 2)) (PreH28 : ((node_tag (n)) <> 1)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M0 t1 n )) (PreH34 : (rc_valid M0 )) (PreH35 : (store_type M0 t1 tr1 )) (PreH36 : (store_type M0 t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M0 s t1 t2 )) (PreH40 : (t1 = t2)),
  (rc_preserves M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply preserves_trans__app_success; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_4_same_node_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel tr1_3 tr1_3 s_2 s_post )) (PreH8 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M_2 M_post )) (PreH11 : (rc_reservations_same M_2 M_post )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_2 t1 n )) (PreH14 : (store_type M_2 t2 tr2 )) (PreH15 : (store_type M_2 t1 tr1 )) (PreH16 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH17 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH20 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH21 : (rc_valid M_2 )) (PreH22 : (rc_preserves M0 M_2 )) (PreH23 : (rc_reservations_same M0 M_2 )) (PreH24 : (store_type M0 (node_b (n)) tr1_3 )) (PreH25 : (store_type M0 (node_a (n)) tr1_2 )) (PreH26 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH27 : ((node_tag (n)) = 2)) (PreH28 : ((node_tag (n)) <> 1)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M0 t1 n )) (PreH34 : (rc_valid M0 )) (PreH35 : (store_type M0 t1 tr1 )) (PreH36 : (store_type M0 t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M0 s t1 t2 )) (PreH40 : (t1 = t2)),
  (infer_result 2 M0 s t1 t1 0 M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply infer_binary_normal__app_success with (Mc := M_2) (sc := s_2); eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_4_same_node_split_goal_4 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel tr1_3 tr1_3 s_2 s_post )) (PreH8 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M_2 M_post )) (PreH11 : (rc_reservations_same M_2 M_post )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_2 t1 n )) (PreH14 : (store_type M_2 t2 tr2 )) (PreH15 : (store_type M_2 t1 tr1 )) (PreH16 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH17 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH20 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH21 : (rc_valid M_2 )) (PreH22 : (rc_preserves M0 M_2 )) (PreH23 : (rc_reservations_same M0 M_2 )) (PreH24 : (store_type M0 (node_b (n)) tr1_3 )) (PreH25 : (store_type M0 (node_a (n)) tr1_2 )) (PreH26 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH27 : ((node_tag (n)) = 2)) (PreH28 : ((node_tag (n)) <> 1)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <> 3)) (PreH31 : ((node_tag (n)) <= 3)) (PreH32 : (0 <= (node_tag (n)))) (PreH33 : (node_at M0 t1 n )) (PreH34 : (rc_valid M0 )) (PreH35 : (store_type M0 t1 tr1 )) (PreH36 : (store_type M0 t2 tr2 )) (PreH37 : (repr_rel_node s tr1 tr1 )) (PreH38 : (repr_rel_node s tr2 tr2 )) (PreH39 : (rc_capacity 2 M0 s t1 t2 )) (PreH40 : (t1 = t2)),
  (unify_rel tr1 tr2 s s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst t1.
  assert (tr1 = tr2) as E by (eapply decode_type_unique; eauto).
  subst tr2 tr1.
  eapply unify_rel_apply with (s1 := s_2); eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_4_same_node : atype_unify2_return_wit_4_same_node.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 s_post_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_4_same_node_split_goal_1, proof_of_atype_unify2_return_wit_4_same_node_split_goal_2, proof_of_atype_unify2_return_wit_4_same_node_split_goal_3, proof_of_atype_unify2_return_wit_4_same_node_split_goal_4.
    subst t2; rewrite PreH6; eapply proof_of_atype_unify2_return_wit_4_same_node_split_goal_3; eauto.
    + subst retval retval_2; exact PreH8.
    + rewrite <- PreH26; symmetry; eapply decode_type_unique; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_5_same_node_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M_2 M_post )) (PreH10 : (rc_reservations_same M_2 M_post )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_2 t1 n )) (PreH13 : (store_type M_2 t2 tr2 )) (PreH14 : (store_type M_2 t1 tr1 )) (PreH15 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH16 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH19 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH20 : (rc_valid M_2 )) (PreH21 : (rc_preserves M0 M_2 )) (PreH22 : (rc_reservations_same M0 M_2 )) (PreH23 : (store_type M0 (node_b (n)) tr1_3 )) (PreH24 : (store_type M0 (node_a (n)) tr1_2 )) (PreH25 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH26 : ((node_tag (n)) = 2)) (PreH27 : ((node_tag (n)) <> 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M0 t1 n )) (PreH33 : (rc_valid M0 )) (PreH34 : (store_type M0 t1 tr1 )) (PreH35 : (store_type M0 t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M0 s t1 t2 )) (PreH39 : (t1 = t2)),
  (rc_reservations_same M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold rc_reservations_same in *.
  intro p; etransitivity; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_5_same_node_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M_2 M_post )) (PreH10 : (rc_reservations_same M_2 M_post )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_2 t1 n )) (PreH13 : (store_type M_2 t2 tr2 )) (PreH14 : (store_type M_2 t1 tr1 )) (PreH15 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH16 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH19 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH20 : (rc_valid M_2 )) (PreH21 : (rc_preserves M0 M_2 )) (PreH22 : (rc_reservations_same M0 M_2 )) (PreH23 : (store_type M0 (node_b (n)) tr1_3 )) (PreH24 : (store_type M0 (node_a (n)) tr1_2 )) (PreH25 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH26 : ((node_tag (n)) = 2)) (PreH27 : ((node_tag (n)) <> 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M0 t1 n )) (PreH33 : (rc_valid M0 )) (PreH34 : (store_type M0 t1 tr1 )) (PreH35 : (store_type M0 t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M0 s t1 t2 )) (PreH39 : (t1 = t2)),
  (rc_preserves M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply preserves_trans__app_success; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_5_same_node_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M_2 M_post )) (PreH10 : (rc_reservations_same M_2 M_post )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_2 t1 n )) (PreH13 : (store_type M_2 t2 tr2 )) (PreH14 : (store_type M_2 t1 tr1 )) (PreH15 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH16 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH19 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH20 : (rc_valid M_2 )) (PreH21 : (rc_preserves M0 M_2 )) (PreH22 : (rc_reservations_same M0 M_2 )) (PreH23 : (store_type M0 (node_b (n)) tr1_3 )) (PreH24 : (store_type M0 (node_a (n)) tr1_2 )) (PreH25 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH26 : ((node_tag (n)) = 2)) (PreH27 : ((node_tag (n)) <> 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M0 t1 n )) (PreH33 : (rc_valid M0 )) (PreH34 : (store_type M0 t1 tr1 )) (PreH35 : (store_type M0 t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M0 s t1 t2 )) (PreH39 : (t1 = t2)),
  (infer_result 2 M0 s t1 t1 retval_2 M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply infer_binary_normal__app_success with (Mc := M_2) (sc := s_2); eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_5_same_node : atype_unify2_return_wit_5_same_node.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 s_post_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_5_same_node_split_goal_1, proof_of_atype_unify2_return_wit_5_same_node_split_goal_2, proof_of_atype_unify2_return_wit_5_same_node_split_goal_3.
    subst t2; eapply proof_of_atype_unify2_return_wit_5_same_node_split_goal_3; eauto.
    rewrite <- PreH25; symmetry; eapply decode_type_unique; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_6_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel tr1_3 tr2_3 s_2 s_post )) (PreH11 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M_2 M_post )) (PreH14 : (rc_reservations_same M_2 M_post )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_2 t1 n )) (PreH17 : (node_at M_2 t2 n_2 )) (PreH18 : (store_type M_2 t2 tr2 )) (PreH19 : (store_type M_2 t1 tr1 )) (PreH20 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH21 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH22 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH23 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH26 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH27 : (rc_valid M_2 )) (PreH28 : (rc_preserves M0 M_2 )) (PreH29 : (rc_reservations_same M0 M_2 )) (PreH30 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH31 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH32 : (tr2 = (TApply (tr2_2) (tr2_3)))) (PreH33 : (store_type M0 (node_b (n)) tr1_3 )) (PreH34 : (store_type M0 (node_a (n)) tr1_2 )) (PreH35 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH36 : ((node_tag (n)) = 2)) (PreH37 : ((node_tag (n)) <> 1)) (PreH38 : ((node_tag (n)) = (node_tag (n_2)))) (PreH39 : ((node_tag (n_2)) <> 3)) (PreH40 : ((node_tag (n_2)) <= 3)) (PreH41 : (0 <= (node_tag (n_2)))) (PreH42 : (node_at M0 t2 n_2 )) (PreH43 : ((node_tag (n)) <> 3)) (PreH44 : ((node_tag (n)) <= 3)) (PreH45 : (0 <= (node_tag (n)))) (PreH46 : (node_at M0 t1 n )) (PreH47 : (rc_valid M0 )) (PreH48 : (store_type M0 t1 tr1 )) (PreH49 : (store_type M0 t2 tr2 )) (PreH50 : (repr_rel_node s tr1 tr1 )) (PreH51 : (repr_rel_node s tr2 tr2 )) (PreH52 : (rc_capacity 2 M0 s t1 t2 )) (PreH53 : (t1 <> t2)),
  (rc_reservations_same M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold rc_reservations_same in *.
  intro p; etransitivity; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_6_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel tr1_3 tr2_3 s_2 s_post )) (PreH11 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M_2 M_post )) (PreH14 : (rc_reservations_same M_2 M_post )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_2 t1 n )) (PreH17 : (node_at M_2 t2 n_2 )) (PreH18 : (store_type M_2 t2 tr2 )) (PreH19 : (store_type M_2 t1 tr1 )) (PreH20 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH21 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH22 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH23 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH26 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH27 : (rc_valid M_2 )) (PreH28 : (rc_preserves M0 M_2 )) (PreH29 : (rc_reservations_same M0 M_2 )) (PreH30 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH31 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH32 : (tr2 = (TApply (tr2_2) (tr2_3)))) (PreH33 : (store_type M0 (node_b (n)) tr1_3 )) (PreH34 : (store_type M0 (node_a (n)) tr1_2 )) (PreH35 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH36 : ((node_tag (n)) = 2)) (PreH37 : ((node_tag (n)) <> 1)) (PreH38 : ((node_tag (n)) = (node_tag (n_2)))) (PreH39 : ((node_tag (n_2)) <> 3)) (PreH40 : ((node_tag (n_2)) <= 3)) (PreH41 : (0 <= (node_tag (n_2)))) (PreH42 : (node_at M0 t2 n_2 )) (PreH43 : ((node_tag (n)) <> 3)) (PreH44 : ((node_tag (n)) <= 3)) (PreH45 : (0 <= (node_tag (n)))) (PreH46 : (node_at M0 t1 n )) (PreH47 : (rc_valid M0 )) (PreH48 : (store_type M0 t1 tr1 )) (PreH49 : (store_type M0 t2 tr2 )) (PreH50 : (repr_rel_node s tr1 tr1 )) (PreH51 : (repr_rel_node s tr2 tr2 )) (PreH52 : (rc_capacity 2 M0 s t1 t2 )) (PreH53 : (t1 <> t2)),
  (rc_preserves M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply preserves_trans__app_success; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_6_distinct_nodes_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel tr1_3 tr2_3 s_2 s_post )) (PreH11 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M_2 M_post )) (PreH14 : (rc_reservations_same M_2 M_post )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_2 t1 n )) (PreH17 : (node_at M_2 t2 n_2 )) (PreH18 : (store_type M_2 t2 tr2 )) (PreH19 : (store_type M_2 t1 tr1 )) (PreH20 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH21 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH22 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH23 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH26 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH27 : (rc_valid M_2 )) (PreH28 : (rc_preserves M0 M_2 )) (PreH29 : (rc_reservations_same M0 M_2 )) (PreH30 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH31 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH32 : (tr2 = (TApply (tr2_2) (tr2_3)))) (PreH33 : (store_type M0 (node_b (n)) tr1_3 )) (PreH34 : (store_type M0 (node_a (n)) tr1_2 )) (PreH35 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH36 : ((node_tag (n)) = 2)) (PreH37 : ((node_tag (n)) <> 1)) (PreH38 : ((node_tag (n)) = (node_tag (n_2)))) (PreH39 : ((node_tag (n_2)) <> 3)) (PreH40 : ((node_tag (n_2)) <= 3)) (PreH41 : (0 <= (node_tag (n_2)))) (PreH42 : (node_at M0 t2 n_2 )) (PreH43 : ((node_tag (n)) <> 3)) (PreH44 : ((node_tag (n)) <= 3)) (PreH45 : (0 <= (node_tag (n)))) (PreH46 : (node_at M0 t1 n )) (PreH47 : (rc_valid M0 )) (PreH48 : (store_type M0 t1 tr1 )) (PreH49 : (store_type M0 t2 tr2 )) (PreH50 : (repr_rel_node s tr1 tr1 )) (PreH51 : (repr_rel_node s tr2 tr2 )) (PreH52 : (rc_capacity 2 M0 s t1 t2 )) (PreH53 : (t1 <> t2)),
  (infer_result 2 M0 s t1 t2 0 M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply infer_binary_normal__app_success with (Mc := M_2) (sc := s_2); eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_6_distinct_nodes_split_goal_4 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel tr1_3 tr2_3 s_2 s_post )) (PreH11 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M_2 M_post )) (PreH14 : (rc_reservations_same M_2 M_post )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_2 t1 n )) (PreH17 : (node_at M_2 t2 n_2 )) (PreH18 : (store_type M_2 t2 tr2 )) (PreH19 : (store_type M_2 t1 tr1 )) (PreH20 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH21 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH22 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH23 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH26 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH27 : (rc_valid M_2 )) (PreH28 : (rc_preserves M0 M_2 )) (PreH29 : (rc_reservations_same M0 M_2 )) (PreH30 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH31 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH32 : (tr2 = (TApply (tr2_2) (tr2_3)))) (PreH33 : (store_type M0 (node_b (n)) tr1_3 )) (PreH34 : (store_type M0 (node_a (n)) tr1_2 )) (PreH35 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH36 : ((node_tag (n)) = 2)) (PreH37 : ((node_tag (n)) <> 1)) (PreH38 : ((node_tag (n)) = (node_tag (n_2)))) (PreH39 : ((node_tag (n_2)) <> 3)) (PreH40 : ((node_tag (n_2)) <= 3)) (PreH41 : (0 <= (node_tag (n_2)))) (PreH42 : (node_at M0 t2 n_2 )) (PreH43 : ((node_tag (n)) <> 3)) (PreH44 : ((node_tag (n)) <= 3)) (PreH45 : (0 <= (node_tag (n)))) (PreH46 : (node_at M0 t1 n )) (PreH47 : (rc_valid M0 )) (PreH48 : (store_type M0 t1 tr1 )) (PreH49 : (store_type M0 t2 tr2 )) (PreH50 : (repr_rel_node s tr1 tr1 )) (PreH51 : (repr_rel_node s tr2 tr2 )) (PreH52 : (rc_capacity 2 M0 s t1 t2 )) (PreH53 : (t1 <> t2)),
  (unify_rel tr1 tr2 s s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr1 tr2.
  eapply unify_rel_apply with (s1 := s_2); eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_6_distinct_nodes : atype_unify2_return_wit_6_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 s_post_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_6_distinct_nodes_split_goal_1, proof_of_atype_unify2_return_wit_6_distinct_nodes_split_goal_2, proof_of_atype_unify2_return_wit_6_distinct_nodes_split_goal_3, proof_of_atype_unify2_return_wit_6_distinct_nodes_split_goal_4.
    rewrite PreH9; exact (@proof_of_atype_unify2_return_wit_6_distinct_nodes_split_goal_3 tr2 tr1 s M0 t1 t2 n n_2 a b a_2 b_2 M_post s_post retval M_post_2 s_post_2 retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53).
Qed.

Lemma proof_of_atype_unify2_return_wit_7_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M_2 M_post )) (PreH13 : (rc_reservations_same M_2 M_post )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_2 t1 n )) (PreH16 : (node_at M_2 t2 n_2 )) (PreH17 : (store_type M_2 t2 tr2 )) (PreH18 : (store_type M_2 t1 tr1 )) (PreH19 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH20 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH21 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH22 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH25 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH26 : (rc_valid M_2 )) (PreH27 : (rc_preserves M0 M_2 )) (PreH28 : (rc_reservations_same M0 M_2 )) (PreH29 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH30 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH31 : (tr2 = (TApply (tr2_2) (tr2_3)))) (PreH32 : (store_type M0 (node_b (n)) tr1_3 )) (PreH33 : (store_type M0 (node_a (n)) tr1_2 )) (PreH34 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH35 : ((node_tag (n)) = 2)) (PreH36 : ((node_tag (n)) <> 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M0 t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M0 t1 n )) (PreH46 : (rc_valid M0 )) (PreH47 : (store_type M0 t1 tr1 )) (PreH48 : (store_type M0 t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M0 s t1 t2 )) (PreH52 : (t1 <> t2)),
  (rc_reservations_same M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold rc_reservations_same in *.
  intro p; etransitivity; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_7_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M_2 M_post )) (PreH13 : (rc_reservations_same M_2 M_post )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_2 t1 n )) (PreH16 : (node_at M_2 t2 n_2 )) (PreH17 : (store_type M_2 t2 tr2 )) (PreH18 : (store_type M_2 t1 tr1 )) (PreH19 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH20 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH21 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH22 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH25 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH26 : (rc_valid M_2 )) (PreH27 : (rc_preserves M0 M_2 )) (PreH28 : (rc_reservations_same M0 M_2 )) (PreH29 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH30 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH31 : (tr2 = (TApply (tr2_2) (tr2_3)))) (PreH32 : (store_type M0 (node_b (n)) tr1_3 )) (PreH33 : (store_type M0 (node_a (n)) tr1_2 )) (PreH34 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH35 : ((node_tag (n)) = 2)) (PreH36 : ((node_tag (n)) <> 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M0 t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M0 t1 n )) (PreH46 : (rc_valid M0 )) (PreH47 : (store_type M0 t1 tr1 )) (PreH48 : (store_type M0 t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M0 s t1 t2 )) (PreH52 : (t1 <> t2)),
  (rc_preserves M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply preserves_trans__app_success; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_7_distinct_nodes_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M_2 M_post )) (PreH13 : (rc_reservations_same M_2 M_post )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_2 t1 n )) (PreH16 : (node_at M_2 t2 n_2 )) (PreH17 : (store_type M_2 t2 tr2 )) (PreH18 : (store_type M_2 t1 tr1 )) (PreH19 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH20 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH21 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH22 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH25 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH26 : (rc_valid M_2 )) (PreH27 : (rc_preserves M0 M_2 )) (PreH28 : (rc_reservations_same M0 M_2 )) (PreH29 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH30 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH31 : (tr2 = (TApply (tr2_2) (tr2_3)))) (PreH32 : (store_type M0 (node_b (n)) tr1_3 )) (PreH33 : (store_type M0 (node_a (n)) tr1_2 )) (PreH34 : (tr1 = (TApply (tr1_2) (tr1_3)))) (PreH35 : ((node_tag (n)) = 2)) (PreH36 : ((node_tag (n)) <> 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M0 t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M0 t1 n )) (PreH46 : (rc_valid M0 )) (PreH47 : (store_type M0 t1 tr1 )) (PreH48 : (store_type M0 t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M0 s t1 t2 )) (PreH52 : (t1 <> t2)),
  (infer_result 2 M0 s t1 t2 retval_2 M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply infer_binary_normal__app_success with (Mc := M_2) (sc := s_2); eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_7_distinct_nodes : atype_unify2_return_wit_7_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 s_post_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_7_distinct_nodes_split_goal_1, proof_of_atype_unify2_return_wit_7_distinct_nodes_split_goal_2, proof_of_atype_unify2_return_wit_7_distinct_nodes_split_goal_3.
Qed.

Lemma proof_of_atype_unify2_return_wit_8_same_node_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (b: TypeTree) (M_post: RcState) (s_post: sol) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) tr1_2 )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval <> 0)) (PreH8 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M0 M_post )) (PreH11 : (rc_reservations_same M0 M_post )) (PreH12 : (store_type M0 (node_b (n)) b )) (PreH13 : (store_type M0 (node_a (n)) tr1_2 )) (PreH14 : (tr1 = (TApply (tr1_2) (b)))) (PreH15 : ((node_tag (n)) = 2)) (PreH16 : ((node_tag (n)) <> 1)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <> 3)) (PreH19 : ((node_tag (n)) <= 3)) (PreH20 : (0 <= (node_tag (n)))) (PreH21 : (node_at M0 t1 n )) (PreH22 : (rc_valid M0 )) (PreH23 : (store_type M0 t1 tr1 )) (PreH24 : (store_type M0 t2 tr2 )) (PreH25 : (repr_rel_node s tr1 tr1 )) (PreH26 : (repr_rel_node s tr2 tr2 )) (PreH27 : (rc_capacity 2 M0 s t1 t2 )) (PreH28 : (t1 = t2)),
  (infer_result 2 M0 s t1 t1 retval M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply infer_binary_failure__binary_failure; eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_8_same_node : atype_unify2_return_wit_8_same_node.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_8_same_node_split_goal_1.
    rewrite <- PreH28; exact (@proof_of_atype_unify2_return_wit_8_same_node_split_goal_1 tr2 tr1 s M0 t1 t2 n a b M_post s_post retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28).
Qed.

Lemma proof_of_atype_unify2_return_wit_9_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (b: TypeTree) (tr2_2: TypeTree) (b_2: TypeTree) (M_post: RcState) (s_post: sol) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval <> 0)) (PreH11 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M0 M_post )) (PreH14 : (rc_reservations_same M0 M_post )) (PreH15 : (store_type M0 (node_b (n_2)) b_2 )) (PreH16 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH17 : (tr2 = (TApply (tr2_2) (b_2)))) (PreH18 : (store_type M0 (node_b (n)) b )) (PreH19 : (store_type M0 (node_a (n)) tr1_2 )) (PreH20 : (tr1 = (TApply (tr1_2) (b)))) (PreH21 : ((node_tag (n)) = 2)) (PreH22 : ((node_tag (n)) <> 1)) (PreH23 : ((node_tag (n)) = (node_tag (n_2)))) (PreH24 : ((node_tag (n_2)) <> 3)) (PreH25 : ((node_tag (n_2)) <= 3)) (PreH26 : (0 <= (node_tag (n_2)))) (PreH27 : (node_at M0 t2 n_2 )) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M0 t1 n )) (PreH32 : (rc_valid M0 )) (PreH33 : (store_type M0 t1 tr1 )) (PreH34 : (store_type M0 t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M0 s t1 t2 )) (PreH38 : (t1 <> t2)),
  (infer_result 2 M0 s t1 t2 retval M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply infer_binary_failure__binary_failure; eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_9_distinct_nodes : atype_unify2_return_wit_9_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_9_distinct_nodes_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_return_wit_10_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel tr1_3 tr2_3 s_2 s_post )) (PreH11 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M_2 M_post )) (PreH14 : (rc_reservations_same M_2 M_post )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_2 t1 n )) (PreH17 : (node_at M_2 t2 n_2 )) (PreH18 : (store_type M_2 t2 tr2 )) (PreH19 : (store_type M_2 t1 tr1 )) (PreH20 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH21 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH22 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH23 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH26 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH27 : (rc_valid M_2 )) (PreH28 : (rc_preserves M0 M_2 )) (PreH29 : (rc_reservations_same M0 M_2 )) (PreH30 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH31 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH32 : (tr2 = (TArrow (tr2_2) (tr2_3)))) (PreH33 : (store_type M0 (node_b (n)) tr1_3 )) (PreH34 : (store_type M0 (node_a (n)) tr1_2 )) (PreH35 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH36 : ((node_tag (n)) = 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M0 t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M0 t1 n )) (PreH46 : (rc_valid M0 )) (PreH47 : (store_type M0 t1 tr1 )) (PreH48 : (store_type M0 t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M0 s t1 t2 )) (PreH52 : (t1 <> t2)),
  (rc_reservations_same M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold rc_reservations_same in *; intro p; etransitivity; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_10_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel tr1_3 tr2_3 s_2 s_post )) (PreH11 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M_2 M_post )) (PreH14 : (rc_reservations_same M_2 M_post )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_2 t1 n )) (PreH17 : (node_at M_2 t2 n_2 )) (PreH18 : (store_type M_2 t2 tr2 )) (PreH19 : (store_type M_2 t1 tr1 )) (PreH20 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH21 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH22 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH23 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH26 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH27 : (rc_valid M_2 )) (PreH28 : (rc_preserves M0 M_2 )) (PreH29 : (rc_reservations_same M0 M_2 )) (PreH30 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH31 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH32 : (tr2 = (TArrow (tr2_2) (tr2_3)))) (PreH33 : (store_type M0 (node_b (n)) tr1_3 )) (PreH34 : (store_type M0 (node_a (n)) tr1_2 )) (PreH35 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH36 : ((node_tag (n)) = 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M0 t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M0 t1 n )) (PreH46 : (rc_valid M0 )) (PreH47 : (store_type M0 t1 tr1 )) (PreH48 : (store_type M0 t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M0 s t1 t2 )) (PreH52 : (t1 <> t2)),
  (rc_preserves M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply preserves_trans__app_success; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_10_distinct_nodes_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel tr1_3 tr2_3 s_2 s_post )) (PreH11 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M_2 M_post )) (PreH14 : (rc_reservations_same M_2 M_post )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_2 t1 n )) (PreH17 : (node_at M_2 t2 n_2 )) (PreH18 : (store_type M_2 t2 tr2 )) (PreH19 : (store_type M_2 t1 tr1 )) (PreH20 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH21 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH22 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH23 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH26 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH27 : (rc_valid M_2 )) (PreH28 : (rc_preserves M0 M_2 )) (PreH29 : (rc_reservations_same M0 M_2 )) (PreH30 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH31 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH32 : (tr2 = (TArrow (tr2_2) (tr2_3)))) (PreH33 : (store_type M0 (node_b (n)) tr1_3 )) (PreH34 : (store_type M0 (node_a (n)) tr1_2 )) (PreH35 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH36 : ((node_tag (n)) = 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M0 t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M0 t1 n )) (PreH46 : (rc_valid M0 )) (PreH47 : (store_type M0 t1 tr1 )) (PreH48 : (store_type M0 t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M0 s t1 t2 )) (PreH52 : (t1 <> t2)),
  (infer_result 2 M0 s t1 t2 0 M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  subst retval_2.
  eapply infer_binary_normal__arrow_success with
    (Mc := M_2) (sc := s_2) (n1 := n) (n2 := n_2); eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_10_distinct_nodes_split_goal_4 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 = 0)) (PreH10 : (unify_rel tr1_3 tr2_3 s_2 s_post )) (PreH11 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M_2 M_post )) (PreH14 : (rc_reservations_same M_2 M_post )) (PreH15 : (retval = 0)) (PreH16 : (node_at M_2 t1 n )) (PreH17 : (node_at M_2 t2 n_2 )) (PreH18 : (store_type M_2 t2 tr2 )) (PreH19 : (store_type M_2 t1 tr1 )) (PreH20 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH21 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH22 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH23 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH24 : (retval = 0)) (PreH25 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH26 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH27 : (rc_valid M_2 )) (PreH28 : (rc_preserves M0 M_2 )) (PreH29 : (rc_reservations_same M0 M_2 )) (PreH30 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH31 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH32 : (tr2 = (TArrow (tr2_2) (tr2_3)))) (PreH33 : (store_type M0 (node_b (n)) tr1_3 )) (PreH34 : (store_type M0 (node_a (n)) tr1_2 )) (PreH35 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH36 : ((node_tag (n)) = 1)) (PreH37 : ((node_tag (n)) = (node_tag (n_2)))) (PreH38 : ((node_tag (n_2)) <> 3)) (PreH39 : ((node_tag (n_2)) <= 3)) (PreH40 : (0 <= (node_tag (n_2)))) (PreH41 : (node_at M0 t2 n_2 )) (PreH42 : ((node_tag (n)) <> 3)) (PreH43 : ((node_tag (n)) <= 3)) (PreH44 : (0 <= (node_tag (n)))) (PreH45 : (node_at M0 t1 n )) (PreH46 : (rc_valid M0 )) (PreH47 : (store_type M0 t1 tr1 )) (PreH48 : (store_type M0 t2 tr2 )) (PreH49 : (repr_rel_node s tr1 tr1 )) (PreH50 : (repr_rel_node s tr2 tr2 )) (PreH51 : (rc_capacity 2 M0 s t1 t2 )) (PreH52 : (t1 <> t2)),
  (unify_rel tr1 tr2 s s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst tr1 tr2.
  eapply unify_rel_arrow with (s1 := s_2); eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_10_distinct_nodes : atype_unify2_return_wit_10_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 s_post_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_10_distinct_nodes_split_goal_1, proof_of_atype_unify2_return_wit_10_distinct_nodes_split_goal_2, proof_of_atype_unify2_return_wit_10_distinct_nodes_split_goal_3, proof_of_atype_unify2_return_wit_10_distinct_nodes_split_goal_4.
    rewrite PreH9; exact (@proof_of_atype_unify2_return_wit_10_distinct_nodes_split_goal_3 tr2 tr1 s M0 t1 t2 n n_2 a b a_2 b_2 M_post s_post retval M_post_2 s_post_2 retval_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52).
Qed.

Lemma proof_of_atype_unify2_return_wit_11_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M_2 M_post )) (PreH13 : (rc_reservations_same M_2 M_post )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_2 t1 n )) (PreH16 : (node_at M_2 t2 n_2 )) (PreH17 : (store_type M_2 t2 tr2 )) (PreH18 : (store_type M_2 t1 tr1 )) (PreH19 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH20 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH21 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH22 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH25 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH26 : (rc_valid M_2 )) (PreH27 : (rc_preserves M0 M_2 )) (PreH28 : (rc_reservations_same M0 M_2 )) (PreH29 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH30 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH31 : (tr2 = (TArrow (tr2_2) (tr2_3)))) (PreH32 : (store_type M0 (node_b (n)) tr1_3 )) (PreH33 : (store_type M0 (node_a (n)) tr1_2 )) (PreH34 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH35 : ((node_tag (n)) = 1)) (PreH36 : ((node_tag (n)) = (node_tag (n_2)))) (PreH37 : ((node_tag (n_2)) <> 3)) (PreH38 : ((node_tag (n_2)) <= 3)) (PreH39 : (0 <= (node_tag (n_2)))) (PreH40 : (node_at M0 t2 n_2 )) (PreH41 : ((node_tag (n)) <> 3)) (PreH42 : ((node_tag (n)) <= 3)) (PreH43 : (0 <= (node_tag (n)))) (PreH44 : (node_at M0 t1 n )) (PreH45 : (rc_valid M0 )) (PreH46 : (store_type M0 t1 tr1 )) (PreH47 : (store_type M0 t2 tr2 )) (PreH48 : (repr_rel_node s tr1 tr1 )) (PreH49 : (repr_rel_node s tr2 tr2 )) (PreH50 : (rc_capacity 2 M0 s t1 t2 )) (PreH51 : (t1 <> t2)),
  (rc_reservations_same M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold rc_reservations_same in *; intro p; etransitivity; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_11_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M_2 M_post )) (PreH13 : (rc_reservations_same M_2 M_post )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_2 t1 n )) (PreH16 : (node_at M_2 t2 n_2 )) (PreH17 : (store_type M_2 t2 tr2 )) (PreH18 : (store_type M_2 t1 tr1 )) (PreH19 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH20 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH21 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH22 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH25 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH26 : (rc_valid M_2 )) (PreH27 : (rc_preserves M0 M_2 )) (PreH28 : (rc_reservations_same M0 M_2 )) (PreH29 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH30 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH31 : (tr2 = (TArrow (tr2_2) (tr2_3)))) (PreH32 : (store_type M0 (node_b (n)) tr1_3 )) (PreH33 : (store_type M0 (node_a (n)) tr1_2 )) (PreH34 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH35 : ((node_tag (n)) = 1)) (PreH36 : ((node_tag (n)) = (node_tag (n_2)))) (PreH37 : ((node_tag (n_2)) <> 3)) (PreH38 : ((node_tag (n_2)) <= 3)) (PreH39 : (0 <= (node_tag (n_2)))) (PreH40 : (node_at M0 t2 n_2 )) (PreH41 : ((node_tag (n)) <> 3)) (PreH42 : ((node_tag (n)) <= 3)) (PreH43 : (0 <= (node_tag (n)))) (PreH44 : (node_at M0 t1 n )) (PreH45 : (rc_valid M0 )) (PreH46 : (store_type M0 t1 tr1 )) (PreH47 : (store_type M0 t2 tr2 )) (PreH48 : (repr_rel_node s tr1 tr1 )) (PreH49 : (repr_rel_node s tr2 tr2 )) (PreH50 : (rc_capacity 2 M0 s t1 t2 )) (PreH51 : (t1 <> t2)),
  (rc_preserves M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply preserves_trans__app_success; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_11_distinct_nodes_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (tr2_2: TypeTree) (tr2_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t2 n_2 )) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post (node_b (n_2)) tr2_3 )) (PreH4 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH5 : (store_type M_post (node_b (n)) tr1_3 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post t1 tr1 )) (PreH8 : (store_type M_post t2 tr2 )) (PreH9 : (retval_2 <> 0)) (PreH10 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n_2)) retval_2 M_post s_post )) (PreH11 : (rc_valid M_post )) (PreH12 : (rc_preserves M_2 M_post )) (PreH13 : (rc_reservations_same M_2 M_post )) (PreH14 : (retval = 0)) (PreH15 : (node_at M_2 t1 n )) (PreH16 : (node_at M_2 t2 n_2 )) (PreH17 : (store_type M_2 t2 tr2 )) (PreH18 : (store_type M_2 t1 tr1 )) (PreH19 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH20 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH21 : (store_type M_2 (node_a (n_2)) tr2_2 )) (PreH22 : (store_type M_2 (node_b (n_2)) tr2_3 )) (PreH23 : (retval = 0)) (PreH24 : (unify_rel tr1_2 tr2_2 s s_2 )) (PreH25 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_2 s_2 )) (PreH26 : (rc_valid M_2 )) (PreH27 : (rc_preserves M0 M_2 )) (PreH28 : (rc_reservations_same M0 M_2 )) (PreH29 : (store_type M0 (node_b (n_2)) tr2_3 )) (PreH30 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH31 : (tr2 = (TArrow (tr2_2) (tr2_3)))) (PreH32 : (store_type M0 (node_b (n)) tr1_3 )) (PreH33 : (store_type M0 (node_a (n)) tr1_2 )) (PreH34 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH35 : ((node_tag (n)) = 1)) (PreH36 : ((node_tag (n)) = (node_tag (n_2)))) (PreH37 : ((node_tag (n_2)) <> 3)) (PreH38 : ((node_tag (n_2)) <= 3)) (PreH39 : (0 <= (node_tag (n_2)))) (PreH40 : (node_at M0 t2 n_2 )) (PreH41 : ((node_tag (n)) <> 3)) (PreH42 : ((node_tag (n)) <= 3)) (PreH43 : (0 <= (node_tag (n)))) (PreH44 : (node_at M0 t1 n )) (PreH45 : (rc_valid M0 )) (PreH46 : (store_type M0 t1 tr1 )) (PreH47 : (store_type M0 t2 tr2 )) (PreH48 : (repr_rel_node s tr1 tr1 )) (PreH49 : (repr_rel_node s tr2 tr2 )) (PreH50 : (rc_capacity 2 M0 s t1 t2 )) (PreH51 : (t1 <> t2)),
  (infer_result 2 M0 s t1 t2 retval_2 M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  eapply infer_binary_normal__arrow_success with
    (Mc := M_2) (sc := s_2) (n1 := n) (n2 := n_2); eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_11_distinct_nodes : atype_unify2_return_wit_11_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 s_post_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_11_distinct_nodes_split_goal_1, proof_of_atype_unify2_return_wit_11_distinct_nodes_split_goal_2, proof_of_atype_unify2_return_wit_11_distinct_nodes_split_goal_3.
Qed.

Lemma proof_of_atype_unify2_return_wit_12_same_node_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel tr1_3 tr1_3 s_2 s_post )) (PreH8 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M_2 M_post )) (PreH11 : (rc_reservations_same M_2 M_post )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_2 t1 n )) (PreH14 : (store_type M_2 t2 tr2 )) (PreH15 : (store_type M_2 t1 tr1 )) (PreH16 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH17 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH20 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH21 : (rc_valid M_2 )) (PreH22 : (rc_preserves M0 M_2 )) (PreH23 : (rc_reservations_same M0 M_2 )) (PreH24 : (store_type M0 (node_b (n)) tr1_3 )) (PreH25 : (store_type M0 (node_a (n)) tr1_2 )) (PreH26 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH27 : ((node_tag (n)) = 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M0 t1 n )) (PreH33 : (rc_valid M0 )) (PreH34 : (store_type M0 t1 tr1 )) (PreH35 : (store_type M0 t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M0 s t1 t2 )) (PreH39 : (t1 = t2)),
  (rc_reservations_same M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold rc_reservations_same in *; intro p; etransitivity; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_12_same_node_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel tr1_3 tr1_3 s_2 s_post )) (PreH8 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M_2 M_post )) (PreH11 : (rc_reservations_same M_2 M_post )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_2 t1 n )) (PreH14 : (store_type M_2 t2 tr2 )) (PreH15 : (store_type M_2 t1 tr1 )) (PreH16 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH17 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH20 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH21 : (rc_valid M_2 )) (PreH22 : (rc_preserves M0 M_2 )) (PreH23 : (rc_reservations_same M0 M_2 )) (PreH24 : (store_type M0 (node_b (n)) tr1_3 )) (PreH25 : (store_type M0 (node_a (n)) tr1_2 )) (PreH26 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH27 : ((node_tag (n)) = 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M0 t1 n )) (PreH33 : (rc_valid M0 )) (PreH34 : (store_type M0 t1 tr1 )) (PreH35 : (store_type M0 t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M0 s t1 t2 )) (PreH39 : (t1 = t2)),
  (rc_preserves M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply preserves_trans__app_success; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_12_same_node_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel tr1_3 tr1_3 s_2 s_post )) (PreH8 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M_2 M_post )) (PreH11 : (rc_reservations_same M_2 M_post )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_2 t1 n )) (PreH14 : (store_type M_2 t2 tr2 )) (PreH15 : (store_type M_2 t1 tr1 )) (PreH16 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH17 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH20 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH21 : (rc_valid M_2 )) (PreH22 : (rc_preserves M0 M_2 )) (PreH23 : (rc_reservations_same M0 M_2 )) (PreH24 : (store_type M0 (node_b (n)) tr1_3 )) (PreH25 : (store_type M0 (node_a (n)) tr1_2 )) (PreH26 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH27 : ((node_tag (n)) = 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M0 t1 n )) (PreH33 : (rc_valid M0 )) (PreH34 : (store_type M0 t1 tr1 )) (PreH35 : (store_type M0 t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M0 s t1 t2 )) (PreH39 : (t1 = t2)),
  (infer_result 2 M0 s t1 t1 0 M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  subst retval_2.
  subst t1.
  eapply infer_binary_normal__arrow_success with
    (Mc := M_2) (sc := s_2) (n1 := n) (n2 := n); eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_12_same_node_split_goal_4 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 = 0)) (PreH7 : (unify_rel tr1_3 tr1_3 s_2 s_post )) (PreH8 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M_2 M_post )) (PreH11 : (rc_reservations_same M_2 M_post )) (PreH12 : (retval = 0)) (PreH13 : (node_at M_2 t1 n )) (PreH14 : (store_type M_2 t2 tr2 )) (PreH15 : (store_type M_2 t1 tr1 )) (PreH16 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH17 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH18 : (retval = 0)) (PreH19 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH20 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH21 : (rc_valid M_2 )) (PreH22 : (rc_preserves M0 M_2 )) (PreH23 : (rc_reservations_same M0 M_2 )) (PreH24 : (store_type M0 (node_b (n)) tr1_3 )) (PreH25 : (store_type M0 (node_a (n)) tr1_2 )) (PreH26 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH27 : ((node_tag (n)) = 1)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <> 3)) (PreH30 : ((node_tag (n)) <= 3)) (PreH31 : (0 <= (node_tag (n)))) (PreH32 : (node_at M0 t1 n )) (PreH33 : (rc_valid M0 )) (PreH34 : (store_type M0 t1 tr1 )) (PreH35 : (store_type M0 t2 tr2 )) (PreH36 : (repr_rel_node s tr1 tr1 )) (PreH37 : (repr_rel_node s tr2 tr2 )) (PreH38 : (rc_capacity 2 M0 s t1 t2 )) (PreH39 : (t1 = t2)),
  (unify_rel tr1 tr2 s s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst t1.
  assert (tr1 = tr2) as Heq.
  { unfold store_type in *; eapply decode_type_unique; eauto. }
  subst tr2 tr1.
  eapply unify_rel_arrow with (s1 := s_2); eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_12_same_node : atype_unify2_return_wit_12_same_node.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 s_post_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_12_same_node_split_goal_1, proof_of_atype_unify2_return_wit_12_same_node_split_goal_2, proof_of_atype_unify2_return_wit_12_same_node_split_goal_3, proof_of_atype_unify2_return_wit_12_same_node_split_goal_4.
    subst t2; rewrite PreH6; eapply proof_of_atype_unify2_return_wit_12_same_node_split_goal_3; eauto.
    + subst retval retval_2; exact PreH8.
    + rewrite <- PreH26; symmetry; eapply decode_type_unique; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_13_same_node_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M_2 M_post )) (PreH10 : (rc_reservations_same M_2 M_post )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_2 t1 n )) (PreH13 : (store_type M_2 t2 tr2 )) (PreH14 : (store_type M_2 t1 tr1 )) (PreH15 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH16 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH19 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH20 : (rc_valid M_2 )) (PreH21 : (rc_preserves M0 M_2 )) (PreH22 : (rc_reservations_same M0 M_2 )) (PreH23 : (store_type M0 (node_b (n)) tr1_3 )) (PreH24 : (store_type M0 (node_a (n)) tr1_2 )) (PreH25 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH26 : ((node_tag (n)) = 1)) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M0 t1 n )) (PreH32 : (rc_valid M0 )) (PreH33 : (store_type M0 t1 tr1 )) (PreH34 : (store_type M0 t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M0 s t1 t2 )) (PreH38 : (t1 = t2)),
  (rc_reservations_same M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold rc_reservations_same in *; intro p; etransitivity; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_13_same_node_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M_2 M_post )) (PreH10 : (rc_reservations_same M_2 M_post )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_2 t1 n )) (PreH13 : (store_type M_2 t2 tr2 )) (PreH14 : (store_type M_2 t1 tr1 )) (PreH15 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH16 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH19 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH20 : (rc_valid M_2 )) (PreH21 : (rc_preserves M0 M_2 )) (PreH22 : (rc_reservations_same M0 M_2 )) (PreH23 : (store_type M0 (node_b (n)) tr1_3 )) (PreH24 : (store_type M0 (node_a (n)) tr1_2 )) (PreH25 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH26 : ((node_tag (n)) = 1)) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M0 t1 n )) (PreH32 : (rc_valid M0 )) (PreH33 : (store_type M0 t1 tr1 )) (PreH34 : (store_type M0 t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M0 s t1 t2 )) (PreH38 : (t1 = t2)),
  (rc_preserves M0 M_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply preserves_trans__app_success; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_13_same_node_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (tr1_3: TypeTree) (M_2: RcState) (s_2: sol) (retval: Z) (M_post: RcState) (s_post: sol) (retval_2: Z) (PreH1 : (node_at M_post t1 n )) (PreH2 : (store_type M_post (node_b (n)) tr1_3 )) (PreH3 : (store_type M_post (node_a (n)) tr1_2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post t2 tr2 )) (PreH6 : (retval_2 <> 0)) (PreH7 : (infer_result 0 M_2 s_2 (node_b (n)) (node_b (n)) retval_2 M_post s_post )) (PreH8 : (rc_valid M_post )) (PreH9 : (rc_preserves M_2 M_post )) (PreH10 : (rc_reservations_same M_2 M_post )) (PreH11 : (retval = 0)) (PreH12 : (node_at M_2 t1 n )) (PreH13 : (store_type M_2 t2 tr2 )) (PreH14 : (store_type M_2 t1 tr1 )) (PreH15 : (store_type M_2 (node_a (n)) tr1_2 )) (PreH16 : (store_type M_2 (node_b (n)) tr1_3 )) (PreH17 : (retval = 0)) (PreH18 : (unify_rel tr1_2 tr1_2 s s_2 )) (PreH19 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_2 s_2 )) (PreH20 : (rc_valid M_2 )) (PreH21 : (rc_preserves M0 M_2 )) (PreH22 : (rc_reservations_same M0 M_2 )) (PreH23 : (store_type M0 (node_b (n)) tr1_3 )) (PreH24 : (store_type M0 (node_a (n)) tr1_2 )) (PreH25 : (tr1 = (TArrow (tr1_2) (tr1_3)))) (PreH26 : ((node_tag (n)) = 1)) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <> 3)) (PreH29 : ((node_tag (n)) <= 3)) (PreH30 : (0 <= (node_tag (n)))) (PreH31 : (node_at M0 t1 n )) (PreH32 : (rc_valid M0 )) (PreH33 : (store_type M0 t1 tr1 )) (PreH34 : (store_type M0 t2 tr2 )) (PreH35 : (repr_rel_node s tr1 tr1 )) (PreH36 : (repr_rel_node s tr2 tr2 )) (PreH37 : (rc_capacity 2 M0 s t1 t2 )) (PreH38 : (t1 = t2)),
  (infer_result 2 M0 s t1 t1 retval_2 M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  subst t1.
  eapply infer_binary_normal__arrow_success with
    (Mc := M_2) (sc := s_2) (n1 := n) (n2 := n); eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_13_same_node : atype_unify2_return_wit_13_same_node.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post_2 s_post_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_13_same_node_split_goal_1, proof_of_atype_unify2_return_wit_13_same_node_split_goal_2, proof_of_atype_unify2_return_wit_13_same_node_split_goal_3.
    subst t2; eapply proof_of_atype_unify2_return_wit_13_same_node_split_goal_3; eauto.
    rewrite <- PreH25; symmetry; eapply decode_type_unique; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_14_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (tr1_2: TypeTree) (b: TypeTree) (tr2_2: TypeTree) (b_2: TypeTree) (M_post: RcState) (s_post: sol) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (node_at M_post t2 n_2 )) (PreH4 : (store_type M_post t2 tr2 )) (PreH5 : (store_type M_post t1 tr1 )) (PreH6 : (store_type M_post (node_a (n)) tr1_2 )) (PreH7 : (store_type M_post (node_b (n)) b )) (PreH8 : (store_type M_post (node_a (n_2)) tr2_2 )) (PreH9 : (store_type M_post (node_b (n_2)) b_2 )) (PreH10 : (retval <> 0)) (PreH11 : (infer_result 0 M0 s (node_a (n)) (node_a (n_2)) retval M_post s_post )) (PreH12 : (rc_valid M_post )) (PreH13 : (rc_preserves M0 M_post )) (PreH14 : (rc_reservations_same M0 M_post )) (PreH15 : (store_type M0 (node_b (n_2)) b_2 )) (PreH16 : (store_type M0 (node_a (n_2)) tr2_2 )) (PreH17 : (tr2 = (TArrow (tr2_2) (b_2)))) (PreH18 : (store_type M0 (node_b (n)) b )) (PreH19 : (store_type M0 (node_a (n)) tr1_2 )) (PreH20 : (tr1 = (TArrow (tr1_2) (b)))) (PreH21 : ((node_tag (n)) = 1)) (PreH22 : ((node_tag (n)) = (node_tag (n_2)))) (PreH23 : ((node_tag (n_2)) <> 3)) (PreH24 : ((node_tag (n_2)) <= 3)) (PreH25 : (0 <= (node_tag (n_2)))) (PreH26 : (node_at M0 t2 n_2 )) (PreH27 : ((node_tag (n)) <> 3)) (PreH28 : ((node_tag (n)) <= 3)) (PreH29 : (0 <= (node_tag (n)))) (PreH30 : (node_at M0 t1 n )) (PreH31 : (rc_valid M0 )) (PreH32 : (store_type M0 t1 tr1 )) (PreH33 : (store_type M0 t2 tr2 )) (PreH34 : (repr_rel_node s tr1 tr1 )) (PreH35 : (repr_rel_node s tr2 tr2 )) (PreH36 : (rc_capacity 2 M0 s t1 t2 )) (PreH37 : (t1 <> t2)),
  (infer_result 2 M0 s t1 t2 retval M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply infer_binary_failure__binary_failure; eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_14_distinct_nodes : atype_unify2_return_wit_14_distinct_nodes.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_14_distinct_nodes_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_return_wit_15_same_node_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (tr1_2: TypeTree) (b: TypeTree) (M_post: RcState) (s_post: sol) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (node_at M_post t1 n )) (PreH3 : (store_type M_post t2 tr2 )) (PreH4 : (store_type M_post t1 tr1 )) (PreH5 : (store_type M_post (node_a (n)) tr1_2 )) (PreH6 : (store_type M_post (node_b (n)) b )) (PreH7 : (retval <> 0)) (PreH8 : (infer_result 0 M0 s (node_a (n)) (node_a (n)) retval M_post s_post )) (PreH9 : (rc_valid M_post )) (PreH10 : (rc_preserves M0 M_post )) (PreH11 : (rc_reservations_same M0 M_post )) (PreH12 : (store_type M0 (node_b (n)) b )) (PreH13 : (store_type M0 (node_a (n)) tr1_2 )) (PreH14 : (tr1 = (TArrow (tr1_2) (b)))) (PreH15 : ((node_tag (n)) = 1)) (PreH16 : ((node_tag (n)) <> 3)) (PreH17 : ((node_tag (n)) <> 3)) (PreH18 : ((node_tag (n)) <= 3)) (PreH19 : (0 <= (node_tag (n)))) (PreH20 : (node_at M0 t1 n )) (PreH21 : (rc_valid M0 )) (PreH22 : (store_type M0 t1 tr1 )) (PreH23 : (store_type M0 t2 tr2 )) (PreH24 : (repr_rel_node s tr1 tr1 )) (PreH25 : (repr_rel_node s tr2 tr2 )) (PreH26 : (rc_capacity 2 M0 s t1 t2 )) (PreH27 : (t1 = t2)),
  (infer_result 2 M0 s t1 t1 retval M_post s_post ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply infer_binary_failure__binary_failure; eauto; lia.
Qed.

Lemma proof_of_atype_unify2_return_wit_15_same_node : atype_unify2_return_wit_15_same_node.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists M_post s_post.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; eauto using proof_of_atype_unify2_return_wit_15_same_node_split_goal_1.
    rewrite <- PreH27; exact (@proof_of_atype_unify2_return_wit_15_same_node_split_goal_1 tr2 tr1 s M0 t1 t2 n a b M_post s_post retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27).
Qed.

Lemma proof_of_atype_unify2_return_wit_16_distinct_nodes_split_goal_1 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_tag (n)) <> (node_tag (n_2)))) (PreH2 : ((node_tag (n_2)) <> 3)) (PreH3 : ((node_tag (n_2)) <= 3)) (PreH4 : (0 <= (node_tag (n_2)))) (PreH5 : (node_at M0 t2 n_2 )) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M0 t1 n )) (PreH10 : (rc_valid M0 )) (PreH11 : (store_type M0 t1 tr1 )) (PreH12 : (store_type M0 t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M0 s t1 t2 )) (PreH16 : (t1 <> t2)),
  (rc_reservations_same M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro; reflexivity.
Qed.

Lemma proof_of_atype_unify2_return_wit_16_distinct_nodes_split_goal_2 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_tag (n)) <> (node_tag (n_2)))) (PreH2 : ((node_tag (n_2)) <> 3)) (PreH3 : ((node_tag (n_2)) <= 3)) (PreH4 : (0 <= (node_tag (n_2)))) (PreH5 : (node_at M0 t2 n_2 )) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M0 t1 n )) (PreH10 : (rc_valid M0 )) (PreH11 : (store_type M0 t1 tr1 )) (PreH12 : (store_type M0 t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M0 s t1 t2 )) (PreH16 : (t1 <> t2)),
  (rc_preserves M0 M0 ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply RCMap.preserves_refl.
Qed.

Lemma proof_of_atype_unify2_return_wit_16_distinct_nodes_split_goal_3 :
forall (tr2: TypeTree) (tr1: TypeTree) (s: sol) (M0: RcState) (t1: Z) (t2: Z) (n: TypeNode) (n_2: TypeNode) (PreH1 : ((node_tag (n)) <> (node_tag (n_2)))) (PreH2 : ((node_tag (n_2)) <> 3)) (PreH3 : ((node_tag (n_2)) <= 3)) (PreH4 : (0 <= (node_tag (n_2)))) (PreH5 : (node_at M0 t2 n_2 )) (PreH6 : ((node_tag (n)) <> 3)) (PreH7 : ((node_tag (n)) <= 3)) (PreH8 : (0 <= (node_tag (n)))) (PreH9 : (node_at M0 t1 n )) (PreH10 : (rc_valid M0 )) (PreH11 : (store_type M0 t1 tr1 )) (PreH12 : (store_type M0 t2 tr2 )) (PreH13 : (repr_rel_node s tr1 tr1 )) (PreH14 : (repr_rel_node s tr2 tr2 )) (PreH15 : (rc_capacity 2 M0 s t1 t2 )) (PreH16 : (t1 <> t2)),
  (infer_result 2 M0 s t1 t2 2 M0 s ).
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply mismatch_normal__atom_and_mismatch; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_16_distinct_nodes : atype_unify2_return_wit_16_distinct_nodes.
Proof.
  unfold atype_unify2_return_wit_16_distinct_nodes. right.
  intros M0 s tr1 tr2 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16.
  pose proof (@proof_of_atype_unify2_return_wit_16_distinct_nodes_split_goal_1 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hpart0.
  pose proof (@proof_of_atype_unify2_return_wit_16_distinct_nodes_split_goal_2 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hpart1.
  pose proof (@proof_of_atype_unify2_return_wit_16_distinct_nodes_split_goal_3 tr2 tr1 s M0 t1 t2 n n_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hpart2.
  Exists s.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [assumption | reflexivity | congruence | lia].
Qed.

