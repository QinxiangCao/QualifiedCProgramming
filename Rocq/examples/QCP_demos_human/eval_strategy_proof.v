From AUXLib Require Import int_auto.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_human Require Import eval_strategy_goal.
Import naive_C_Rules.

From SimpleC.EE.QCP_demos_human Require Import eval_lib.
Local Open Scope sac.
Local Open Scope string.

Lemma eval_strategy0_correctness : eval_strategy0.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma eval_strategy1_correctness : eval_strategy1.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst.
  Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.
