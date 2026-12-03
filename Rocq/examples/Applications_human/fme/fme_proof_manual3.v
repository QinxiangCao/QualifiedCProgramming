From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.fme Require Import fme_goal.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.fme Require Import fme_lib.
Import naive_C_Rules.
Local Open Scope sac.

From SimpleC.EE.Applications_human.fme Require Import fme_proof_manual1.
From SimpleC.EE.Applications_human.fme Require Import fme_proof_manual2.

Lemma proof_of_generate_new_constraint_list_entail_wit_1 : generate_new_constraint_list_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists nil l1 l_init nil.
  split_pure_spatial.
  - unfold InequList_seg.
    split_pure_spatial.
    + normalize.
      repeat cancel.
    + dump_pre_spatial; reflexivity.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold generate_new_constraints.
    intros.
    tauto.
Qed.

(* Split goals are no longer generated for generate_new_constraint_list_entail_wit_2.
Lemma proof_of_generate_new_constraint_list_entail_wit_2_split_goal_1 :
  generate_new_constraint_list_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite <- PreH4.
  rewrite <- PreH11.
  exact PreH12.
Qed.

Lemma proof_of_generate_new_constraint_list_entail_wit_2_split_goal_2 :
  generate_new_constraint_list_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold generate_new_constraints_partial.
  destruct l12.
  - exists l4, nil.
    split.
    + intros.
      unfold In.
      tauto.
    + split.
      * apply PreH10.
      * intros Hin.
        intros Hin_nil; inversion Hin_nil.
  - exists l4, nil.
    split.
    + intros.
      split; try tauto.
      unfold In. tauto.
    + split.
      * apply PreH10.
      * intros Hin.
        intros Hin_nil; inversion Hin_nil.
Qed.

Lemma proof_of_generate_new_constraint_list_entail_wit_2_split_goal_3 :
  generate_new_constraint_list_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.
*)

Lemma proof_of_generate_new_constraint_list_entail_wit_2 : generate_new_constraint_list_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l11 x l13 nil l2 l3 l4 p1_coef p1_next.
  split_pure_spatial.
  - normalize.
    cancel.
    cbn [InequList_seg].
    normalize.
    split_pure_spatial.
    + cancel.
      sepcon_assoc_change; cancel.
    + dump_pre_spatial; reflexivity.
  - repeat split_pures.
    all: try (dump_pre_spatial; first [assumption | reflexivity | lia]).
    + dump_pre_spatial; rewrite PreH9, PreH1; reflexivity.
    + dump_pre_spatial; unfold generate_new_constraints_partial.
      exists l4, nil.
      split; [intros; simpl; tauto |].
      split; [simpl; exact PreH10 | intros c Hfalse; inversion Hfalse].
Qed.

Lemma proof_of_generate_new_constraint_list_entail_wit_3 : generate_new_constraint_list_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l11_2 x1 l12_2 (l21 ++ x_2 :: nil) l23
    (c3 :: l3_2) (c3 :: l4_2) p1_coef_2 p1_next.
  split_pure_spatial.
  - rewrite <- PreH8.
    sep_apply (InequList_seg_append l21 x_2 n r2 p2 p2_next p2_coef).
    2: { unfold NULL; lia. }
    2: { unfold NULL; lia. }
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + rewrite <- list_split_adjust.
      rewrite <- PreH5. exact PreH14.
    + apply generate_new_constraints_step.
      split.
      * rewrite <- PreH5; exact PreH16.
      * exact PreH3.
    + rewrite PreH17.
      simpl.
      reflexivity.
    + unfold LP_abs_in_int_range.
      intros c Hin.
      destruct Hin as [Heq | Hin].
      * rewrite <- Heq.
        rewrite PreH8.
        auto.
      * unfold LP_abs_in_int_range in PreH18.
        apply PreH18.
        auto.
Qed.

Lemma proof_of_generate_new_constraint_list_entail_wit_4 : generate_new_constraint_list_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (l11_2 ++ x1 :: nil) l12_2 l3_2 l4_2.
  rewrite PreH1.
  sep_apply (inequlist_0_implies_nil l22).
  Intros.
  split_pure_spatial.
  - sep_apply InequList_seg_append; try easy.
    sep_apply InequList_seg_degeneration.
    rewrite PreH8.
    rewrite H.
    rewrite app_nil_r.
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + rewrite <- list_split_adjust.
      auto.
    + apply generate_new_constraints_complete.
      rewrite PreH8.
      subst l22.
      rewrite app_nil_r.
      exact PreH10.
Qed.

Lemma proof_of_generate_new_constraint_list_return_wit_2 : generate_new_constraint_list_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Left.
  rewrite <- PreH6.
  split_pure_spatial.
  - sep_apply (InequList_seg_append_list l11_2); try easy.
    sep_apply (InequList_seg_append_list l21); try easy.
    subst.
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_generate_new_constraint_list_return_wit_1 : generate_new_constraint_list_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Right.
  Exists l3 l4.
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros.
  split_pure_spatial.
  - sep_apply InequList_seg_degeneration.
    subst.
    rewrite app_nil_r.
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    subst.
    rewrite app_nil_r.
    auto.
Qed.

Lemma proof_of_generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_1 :
  generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold InequList_nth_pos in PreH11.
  unfold InequList_nth_neg in PreH12.
  subst.
  specialize (PreH11 x1 ltac:(apply in_elt)).
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_2 :
  generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold InequList_nth_pos in PreH11.
  unfold InequList_nth_neg in PreH12.
  subst.
  specialize (PreH11 x1 ltac:(apply in_elt)).
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_3 :
  generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold InequList_nth_pos in PreH11.
  unfold InequList_nth_neg in PreH12.
  subst.
  specialize (PreH12 x_2 ltac:(apply in_elt)).
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_4 :
  generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold InequList_nth_pos in PreH11.
  unfold InequList_nth_neg in PreH12.
  subst.
  specialize (PreH12 x_2 ltac:(apply in_elt)).
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_generate_new_constraint_list_partial_solve_wit_3_pure :
  generate_new_constraint_list_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_generate_new_constraint_list_partial_solve_wit_3_pure_split_goal_4.
Qed.
