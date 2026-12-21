From AUXLib Require Import int_auto.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_c_program.
#[local] Existing Instance poly_sll_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_strategy_goal.
Import naive_C_Rules.
From SimpleC.EE.QCP_demos_human Require Import poly_sll_lib.
Local Open Scope sac.
Local Open Scope string.

Lemma poly_sll_strategy1_correctness : poly_sll_strategy1.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma poly_sll_strategy2_correctness : poly_sll_strategy2.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma poly_sll_strategy4_correctness : poly_sll_strategy4.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply sll_zero; [ | tauto].
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma poly_sll_strategy5_correctness : poly_sll_strategy5.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; simpl; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma poly_sll_strategy16_correctness : poly_sll_strategy16.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; simpl; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma poly_sll_strategy17_correctness : poly_sll_strategy17.
  LLM_pre_process ltac:(lia || int_auto).
  destruct l; simpl.
  + Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  + Intros h q.
    destruct l0; simpl.
    - Intros. subst. tauto.
    - Intros h0 q0.
      pose proof (dup_store_ptr (&(p # struct "list" ->ₛ "data")) h h0) as Hdup.
      rewrite eval_addr_expr_spec in Hdup. cbn in Hdup.
      rewrite poly_sll_def_h_program.record_eval_addr_expr_struct_list_data.
      sep_apply_l_atomic Hdup.
      LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma poly_sll_strategy18_correctness : poly_sll_strategy18.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; simpl; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma poly_sll_strategy7_correctness : poly_sll_strategy7.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; simpl; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma poly_sll_strategy10_correctness : poly_sll_strategy10.
  LLM_pre_process ltac:(lia || int_auto).
  simpl.
  Intros h y. Exists y h.
  repeat first [
    rewrite poly_sll_def_h_program.record_eval_addr_expr_struct_list_data in *
  | rewrite poly_sll_def_h_program.record_eval_addr_expr_struct_list_next in *
  ].
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma poly_sll_strategy11_correctness : poly_sll_strategy11.
  LLM_pre_process ltac:(lia || int_auto).
  simpl.
  Exists h y.
  repeat first [
    rewrite poly_sll_def_h_program.record_eval_addr_expr_struct_list_data in *
  | rewrite poly_sll_def_h_program.record_eval_addr_expr_struct_list_next in *
  ].
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma poly_sll_strategy12_correctness : poly_sll_strategy12.
  LLM_pre_process ltac:(lia || int_auto).
  Intros.
  subst.
  sep_apply sllseg_sll.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma poly_sll_strategy8_correctness : poly_sll_strategy8.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- logic_equiv_coq_prop_or.
  Intros.
  sep_apply sll_not_zero; [ | destruct H; unfold NULL; congruence ].
  Intros h y a l0.
  Exists a l0.
  subst.
  simpl.
  Exists h y.
  rewrite <- logic_equiv_coq_prop_or.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma poly_sll_strategy9_correctness : poly_sll_strategy9.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- logic_equiv_coq_prop_or.
  Intros.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  Intros_r A.
  Intros_r l.
  Intros_r x.
  Intros_r l0.
  Intros_r storeA.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  apply_sepcon_adjoint.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  subst.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma poly_sll_strategy19_correctness : poly_sll_strategy19.
  LLM_pre_process ltac:(lia || int_auto).
Qed.
