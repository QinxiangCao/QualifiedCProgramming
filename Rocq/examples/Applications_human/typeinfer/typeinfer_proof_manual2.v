From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.typeinfer Require Import typeinfer_c_program.
From SimpleC.EE.Applications_human.typeinfer Require Import typeinfer_goal.
From SimpleC.EE.Applications_human.typeinfer Require Import typeinfer_lib.
From SimpleC.EE.Applications_human.typeinfer Require Import sound_pv.
Import naive_C_Rules.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.typeinfer.typeinfer_proof_manual1.

Lemma proof_of_atype_unify2_return_wit_13_split_goal_spatial :
  atype_unify2_return_wit_13_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  unfold store_type.
  split_pure_spatial.
  - simpl. cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_atype_unify2_return_wit_13 : atype_unify2_return_wit_13.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_return_wit_13_split_goal_spatial.
Qed.

Lemma proof_of_atype_unify2_return_wit_12_split_goal_1 :
  atype_unify2_return_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  dump_pre_spatial.
  apply (unify_rel_left_var s_pre tr1_prev n tr2_prev tr2);
  tauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_12_split_goal_spatial :
  atype_unify2_return_wit_12_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  unfold store_type.
  split_pure_spatial.
  - simpl. cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_atype_unify2_return_wit_12 : atype_unify2_return_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_return_wit_12_split_goal_spatial.
  - Goal_apply proof_of_atype_unify2_return_wit_12_split_goal_1.
Qed.


Lemma proof_of_atype_unify2_return_wit_11_split_goal_spatial :
  atype_unify2_return_wit_11_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  unfold store_type.
  split_pure_spatial.
  - simpl. cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_atype_unify2_return_wit_11 : atype_unify2_return_wit_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_return_wit_11_split_goal_spatial.
Qed.

Lemma proof_of_atype_unify2_return_wit_10_split_goal_1 :
  atype_unify2_return_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  dump_pre_spatial.
  eapply unify_rel_right_var; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_10_split_goal_spatial :
  atype_unify2_return_wit_10_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  unfold store_type.
  split_pure_spatial.
  - simpl. cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_atype_unify2_return_wit_10 : atype_unify2_return_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_return_wit_10_split_goal_spatial.
  - Goal_apply proof_of_atype_unify2_return_wit_10_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_return_wit_9_split_goal_spatial :
  atype_unify2_return_wit_9_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply from_aux.
  sep_apply from_aux.
  cancel.
Qed.

Lemma proof_of_atype_unify2_return_wit_9 : atype_unify2_return_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_return_wit_9_split_goal_spatial.
Qed.

Lemma proof_of_atype_unify2_return_wit_8_split_goal_spatial :
  atype_unify2_return_wit_8_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  cbn [store_type].
  Exists t1_from t1_to.
  Exists t2_from t2_to.
  simpl. repeat progress cancel.
Qed.

Lemma proof_of_atype_unify2_return_wit_8 : atype_unify2_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_return_wit_8_split_goal_spatial.
Qed.

Lemma proof_of_atype_unify2_return_wit_6_split_goal_1 :
  atype_unify2_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  eapply unify_rel_arrow.
  - rewrite <- PreH10. exact PreH17.
  - rewrite <- PreH11. exact PreH18.
  - exact PreH9.
  - exact PreH6.
Qed.

Lemma proof_of_atype_unify2_return_wit_6_split_goal_spatial :
  atype_unify2_return_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  cbn [store_type].
  Exists t1_from t1_to.
  Exists t2_from t2_to.
  simpl. repeat progress cancel.
Qed.

Lemma proof_of_atype_unify2_return_wit_6 : atype_unify2_return_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_return_wit_6_split_goal_spatial.
  - Goal_apply proof_of_atype_unify2_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_return_wit_7_split_goal_spatial :
  atype_unify2_return_wit_7_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  cbn [store_type].
  Exists t1_from t1_to.
  Exists t2_from t2_to.
  simpl. repeat progress cancel.
Qed.

Lemma proof_of_atype_unify2_return_wit_7 : atype_unify2_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_return_wit_7_split_goal_spatial.
Qed.

Lemma proof_of_atype_unify2_return_wit_5_split_goal_spatial :
  atype_unify2_return_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  cbn [store_type].
  Exists t1_tfn t1_rand.
  Exists t2_tfn t2_rand.
  simpl. repeat progress cancel.
Qed.

Lemma proof_of_atype_unify2_return_wit_5 : atype_unify2_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_return_wit_5_split_goal_spatial.
Qed.

Lemma proof_of_atype_unify2_return_wit_3_split_goal_1 :
  atype_unify2_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  eapply unify_rel_apply.
  - rewrite <- PreH10. exact PreH18.
  - rewrite <- PreH11. exact PreH19.
  - exact PreH9.
  - exact PreH6.
Qed.

Lemma proof_of_atype_unify2_return_wit_3_split_goal_spatial :
  atype_unify2_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  cbn [store_type].
  Exists t1_tfn t1_rand.
  Exists t2_tfn t2_rand.
  simpl. repeat progress cancel.
Qed.

Lemma proof_of_atype_unify2_return_wit_3 : atype_unify2_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_return_wit_3_split_goal_spatial.
  - Goal_apply proof_of_atype_unify2_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_return_wit_4_split_goal_spatial :
  atype_unify2_return_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  cbn [store_type].
  Exists t1_tfn t1_rand.
  Exists t2_tfn t2_rand.
  simpl. repeat progress cancel.
Qed.

Lemma proof_of_atype_unify2_return_wit_4 : atype_unify2_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_return_wit_4_split_goal_spatial.
Qed.

Lemma proof_of_atype_unify2_return_wit_2_split_goal_1 :
  atype_unify2_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  dump_pre_spatial.
  eapply unify_rel_atom; eauto.
Qed.

Lemma proof_of_atype_unify2_return_wit_2_split_goal_spatial :
  atype_unify2_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  cbn [store_type].
  simpl. repeat progress cancel.
Qed.

Lemma proof_of_atype_unify2_return_wit_2 : atype_unify2_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_atype_unify2_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_atype_unify2_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_atype_unify2_return_wit_1_split_goal_spatial :
  atype_unify2_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  cbn [store_type].
  simpl. repeat progress cancel.
Qed.

Lemma proof_of_atype_unify2_return_wit_1 : atype_unify2_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_atype_unify2_which_implies_wit_1 : atype_unify2_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply to_aux.
  cancel.
Qed.

Lemma proof_of_atype_unify2_which_implies_wit_2 : atype_unify2_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  destruct tr1.
  + simpl store_type_aux.
    Exists n.
    Intros_p Htag.
    Intros_p Hlo.
    Intros_p Hhi.
    split_pure_spatial.
    - simpl. cancel.
    - repeat split_pures; dump_pre_spatial; auto.
  + unfold store_type_aux.
    Intros_p Htag.
    exfalso; lia.
  + unfold store_type_aux.
    Intros p1 p2.
    exfalso; lia.
  + unfold store_type_aux.
    Intros p1 p2.
    exfalso; lia.
Qed.

Lemma proof_of_atype_unify2_which_implies_wit_3 : atype_unify2_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply to_aux.
  cancel.
Qed.

Lemma proof_of_atype_unify2_which_implies_wit_4 : atype_unify2_which_implies_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  destruct tr2.
  + simpl store_type_aux.
    Exists n.
    Intros_p Htag.
    Intros_p Hlo.
    Intros_p Hhi.
    split_pure_spatial.
    - simpl. cancel.
    - repeat split_pures; dump_pre_spatial; auto.
  + unfold store_type_aux.
    Intros_p Htag.
    exfalso; lia.
  + unfold store_type_aux.
    Intros p1 p2.
    exfalso; lia.
  + unfold store_type_aux.
    Intros p1 p2.
    exfalso; lia.
Qed.

Lemma proof_of_atype_unify2_which_implies_wit_5_split_goal_spatial :
  atype_unify2_which_implies_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply from_aux.
  cancel.
Qed.

Lemma proof_of_atype_unify2_which_implies_wit_5 : atype_unify2_which_implies_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_atype_unify2_which_implies_wit_5_split_goal_spatial.
Qed.

Lemma helper_1 : forall t1 tr1,
  store_type_aux t1 1 tr1
  |-- EX (t1_to : Z) (tr1_to : TypeTree) (t1_from : Z) (tr1_from : TypeTree),
    “ tr1 = TArrow tr1_from tr1_to ” &&
    “ 1 = 1 ” &&
    &( t1 # struct "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "from") # Ptr |-> t1_from **
    store_type t1_from tr1_from **
    &( t1 # struct "atype" ->ₛ "d" .ₛ "ARROW" .ₛ "to") # Ptr |-> t1_to **
    store_type t1_to tr1_to.
Proof.
  intros.
  destruct tr1; simpl store_type_aux.
  + Intros_p Htag.
    exfalso; lia.
  + Intros_p Htag.
    exfalso; lia.
  + Intros p1 p2.
    exfalso; lia.
  + Intros p1 p2.
    Exists p2 tr1_2 p1 tr1_1.
    split_pure_spatial.
    - simpl. repeat progress cancel.
    - repeat split_pures; dump_pre_spatial; auto.
Qed.

Lemma helper_2: forall t1 tr1,
  store_type_aux t1 2 tr1
  |-- EX (t1_tfn : Z) (tr1_tfn : TypeTree) (t1_rand : Z) (tr1_rand : TypeTree),
    “ tr1 = TApply tr1_tfn tr1_rand ” &&
    “ 2 = 2 ” &&
    &( t1 # struct "atype" ->ₛ "d" .ₛ "APP" .ₛ "tfn") # Ptr |-> t1_tfn **
    store_type t1_tfn tr1_tfn **
    &( t1 # struct "atype" ->ₛ "d" .ₛ "APP" .ₛ "rand") # Ptr |-> t1_rand **
    store_type t1_rand tr1_rand.
Proof.
  intros.
  destruct tr1; simpl store_type_aux.
  + Intros_p Htag.
    exfalso; lia.
  + Intros_p Htag.
    exfalso; lia.
  + Intros p1 p2.
    Exists p1 tr1_1 p2 tr1_2.
    split_pure_spatial.
    - simpl. repeat progress cancel.
    - repeat split_pures; dump_pre_spatial; auto.
  + Intros p1 p2.
    exfalso; lia.
Qed.

Lemma proof_of_atype_unify2_which_implies_wit_6 : atype_unify2_which_implies_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  sep_apply helper_1.
  Intros t1_to tr1_to t1_from tr1_from.
  sep_apply helper_1.
  Intros t2_to tr2_to t2_from tr2_from.
  Exists tr1_from tr1_to tr2_from tr2_to t1_from t1_to t2_from t2_to.
  split_pure_spatial.
  - repeat cancel.
  - repeat split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_atype_unify2_which_implies_wit_7 : atype_unify2_which_implies_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  sep_apply helper_2.
  Intros t1_tfn tr1_tfn t1_rand tr1_rand.
  sep_apply helper_2.
  Intros t2_tfn tr2_tfn t2_rand tr2_rand.
  Exists tr1_tfn tr1_rand tr2_tfn tr2_rand t1_tfn t1_rand t2_tfn t2_rand.
  split_pure_spatial.
  - repeat cancel.
  - repeat split_pures; dump_pre_spatial; auto.
Qed.


Lemma last: forall t1 t1_t tr1,
  t1_t <> 3 -> t1_t <> 2 -> t1_t <> 1 ->
  &( t1 # struct "atype" ->ₛ "t") # Int |-> t1_t **
  store_type_aux t1 t1_t tr1
  |--
    EX (n : Z),
    “ t1_t = 0 ” &&
    “ tr1 = TAtom n ” &&
    &( t1 # struct "atype" ->ₛ "t") # Int |-> t1_t **
    &( t1 # struct "atype" ->ₛ "d" .ₛ "ATOM" .ₛ "name") # Int |-> n.
Proof.
  intros.
  destruct tr1.
  + simpl store_type_aux.
    Intros_p Htag.
    exfalso; lia.
  + simpl store_type_aux.
    Exists n.
    Intros_p Htag.
    split_pure_spatial.
    - simpl. cancel.
    - repeat split_pures; dump_pre_spatial; auto.
  + simpl store_type_aux.
    Intros p1 p2.
    exfalso; lia.
  + simpl store_type_aux.
    Intros p1 p2.
    exfalso; lia.
Qed.

Lemma proof_of_atype_unify2_which_implies_wit_8 : atype_unify2_which_implies_wit_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst.
  sep_apply last; auto.
  Intros n.
  sep_apply last; auto.
  Intros m.
  Exists n m.
  split_pure_spatial.
  - repeat cancel.
  - repeat split_pures; dump_pre_spatial; auto.
Qed.


Lemma proof_of_atype_unify_verify_entail_final :
  atype_unify_verify_entail_final.
Proof.
  unfold atype_unify_verify_entail_final.
  intros s_pre tr1 tr2 t1 t2.
  LLM_pre_process ltac:(int_auto).
  rename s_pre into s_cpre.
  unfold store_compressed_solution at 1.
  Intros local_s_pre.
  Exists local_s_pre tr1 tr2.
  cancel (store_solution &( "res") local_s_pre).
  cancel (store_type t1 tr1).
  cancel (store_type t2 tr2).
  Intros_r retval.
    rewrite <- derivable1_wand_sepcon_adjoint.
  Split.
  - Intros s_post.
    pose proof (unify_soundness tr1 tr2 local_s_pre s_post s_cpre H H1 H0 H3).
    destruct H4 as [s_cpost ?].
    Left.
    Exists s_cpost.
    unfold store_compressed_solution.
    Exists s_post.
    split_pure_spatial.
    + repeat cancel.
    + repeat split_pures; dump_pre_spatial; tauto.
  - Intros s_post.
    Right.
    Exists s_post.
    split_pure_spatial.
    + repeat cancel.
    + dump_pre_spatial; auto.
Qed.
