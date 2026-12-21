From AUXLib Require Import int_auto.
From SimpleC.EE.QCP_demos_human Require Import bst_c_program.
#[local] Existing Instance bst_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_human Require Import bst_strategy_goal.
Import naive_C_Rules.
From SimpleC.EE.QCP_demos_human Require Import sll_lib.
From SimpleC.EE.QCP_demos_human Require Import bst_lib.
Local Open Scope sac.
Local Open Scope string.

Lemma bst_strategy0_correctness : bst_strategy0.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma bst_strategy1_correctness : bst_strategy1.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; simpl; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma bst_strategy2_correctness : bst_strategy2.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed. 

Lemma bst_strategy5_correctness : bst_strategy5.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed. 

Lemma bst_strategy4_correctness : bst_strategy4.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
  simpl. Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.
