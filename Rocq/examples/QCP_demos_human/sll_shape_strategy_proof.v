From AUXLib Require Import int_auto.
From SimpleC.EE.QCP_demos_human Require Import sll_shape_c_program.
#[local] Existing Instance sll_shape_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_human Require Import sll_shape_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_shape_lib.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope string.

Lemma sll_shape_strategy3_correctness : sll_shape_strategy3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply listrep_zero; auto.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy4_correctness : sll_shape_strategy4.
Proof.  
  LLM_pre_process ltac:(lia || int_auto).
  unfold listrep. Exists nil.
  simpl sll. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy5_correctness : sll_shape_strategy5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p = 0) (0 = p)).
  Intros.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  apply_sepcon_adjoint.
  destruct H ; subst ; unfold listrep ; Exists nil ; simpl sll ;Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy6_correctness : sll_shape_strategy6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p = 0) (0 = p)).
  Intros.
  sep_apply listrep_zero.
  - Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  - destruct H ; auto.
Qed.

Lemma sll_shape_strategy14_correctness : sll_shape_strategy14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  unfold lseg. Exists nil. simpl sllseg. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy15_correctness : sll_shape_strategy15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold lseg. Exists nil. simpl sllseg.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma sll_shape_strategy7_correctness : sll_shape_strategy7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma sll_shape_strategy10_correctness : sll_shape_strategy10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply lseg_listrep. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy16_correctness : sll_shape_strategy16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store poly_undef_store].
  rewrite <- (logic_equiv_coq_prop_or (q <> 0) (0 <> q)).
  Intros. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : q <> 0) by (destruct H; auto).
  sep_apply_r_atomic (lseg_lseg p q z).
  cancel (lseg p q).
  sep_apply_r_atomic (lseg_len1 q h z Hq).
  simpl eval_addr_expr.
  cancel.
Qed.

Lemma sll_shape_strategy8_correctness : sll_shape_strategy8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  cbn [poly_store poly_undef_store].
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros. 
  assert (p <> 0) by (destruct H; auto). 
  sep_apply (listrep_nonzero p) ; auto.
  Intros y a.
  Exists a y.
  simpl eval_addr_expr.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  Intros_r q.
  rewrite <- derivable1_wand_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy9_correctness : sll_shape_strategy9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H; auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lseg_len1 p) as Hseg.
  simpl eval_addr_expr in Hseg.
  simpl eval_addr_expr.
  sep_apply Hseg; auto.
  sep_apply lseg_listrep. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed. 

Lemma sll_shape_strategy11_correctness : sll_shape_strategy11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H; auto).
  Split ; [Left | Right] ; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  all: LLM_pre_process ltac:(lia || int_auto).
  all: sep_apply_l_atomic (lseg_len1 p x y H0).
  all: sep_apply_l_atomic (lseg_listrep p y).
  all: cancel.
Qed.

Lemma sll_shape_strategy17_correctness : sll_shape_strategy17.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H; auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (lseg_len1 p); auto.
  sep_apply lseg_lseg. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy18_correctness : sll_shape_strategy18.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply lseg_lseg.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy19_correctness : sll_shape_strategy19.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  assert (p <> 0) by (destruct H; auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  unfold lseg. Exists nil. simpl sllseg. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_shape_strategy20_correctness : sll_shape_strategy20.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  unfold lseg. Exists nil. simpl. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.
