From SimpleC.Verification Require Import StrategyPrelude.
From AUXLib Require Import int_auto.
From SimpleC.EE.QCP_demos_human Require Import sll_strategy_goal sll_c_program.
#[local] Existing Instance sll_c_program.ProgramCEnv | 0.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.sll_lib.
Local Open Scope sac.

Lemma sll_strategy3_correctness : sll_strategy3.
  LLM_pre_process ltac:(lia || int_auto).
  simpl sll.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy4_correctness : sll_strategy4.
  LLM_pre_process ltac:(lia || int_auto).
  simpl sll.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy5_correctness : sll_strategy5.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  subst; simpl.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy6_correctness : sll_strategy6.
  LLM_pre_process ltac:(lia || int_auto).
  Intros.
  subst.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy14_correctness : sll_strategy14.
  LLM_pre_process ltac:(lia || int_auto).
  Intros.
  subst.
  simpl.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy15_correctness : sll_strategy15.  
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; simpl; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy16_correctness : sll_strategy16.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; simpl; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy17_correctness : sll_strategy17.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; simpl; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy18_correctness : sll_strategy18.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  Intros_r l2.
  Intros_r v0.
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  subst.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy19_correctness : sll_strategy19.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  Intros_r l2.
  Intros_r r.
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  subst.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy20_correctness : sll_strategy20.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- logic_equiv_coq_prop_or.
  Intros.
  assert (p = 0) by (destruct H;congruence).
  clear H.
  subst p.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  Intros_r_any.
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  subst x.
  cbn [sll].
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy21_correctness : sll_strategy21.
  LLM_pre_process ltac:(lia || int_auto).
  simpl.
  rewrite <- logic_equiv_coq_prop_or.
  Intros.
  assert (p <> 0) by (destruct H; congruence).
  sep_apply sll_not_zero; [ | tauto].
  Intros y a l0.
  Exists a y l0.
  simpl eval_addr_expr.
  rewrite <- logic_equiv_coq_prop_or.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy22_correctness : sll_strategy22.
  LLM_pre_process ltac:(lia || int_auto).
  simpl.
  rewrite <- logic_equiv_coq_prop_or.
  Intros.
  assert (p <> 0) by (destruct H; congruence).
  Exists (d :: l0).
  rewrite <- logic_equiv_coq_prop_or.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  cbn [sll].
  Exists q.
  simpl eval_addr_expr.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy7_correctness : sll_strategy7.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy10_correctness : sll_strategy10.
  LLM_pre_process ltac:(lia || int_auto).
  simpl.
  Intros y.
  Exists y.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy11_correctness : sll_strategy11.
  LLM_pre_process ltac:(lia || int_auto).
  simpl.
  Exists y.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy8_correctness : sll_strategy8.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros.
  sep_apply (sll_not_zero p); [ | destruct H; intuition].
  Intros y a l0.
  Exists a l0.
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  simpl.
  Exists y.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  Intros_r x.
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma sll_strategy9_correctness : sll_strategy9.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- (logic_equiv_coq_prop_or (p <> 0) (0 <> p)).
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  Intros_r l.
  Intros_r x.
  Intros_r l0.
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  subst.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.


