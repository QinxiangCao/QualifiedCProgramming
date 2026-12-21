From AUXLib Require Import int_auto.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_c_program.
#[local] Existing Instance functional_queue_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import sll_lib.
From SimpleC.EE.QCP_demos_human Require Import functional_queue_lib.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope string.

Lemma functional_queue_strategy0_correctness : functional_queue_strategy0.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.

Lemma functional_queue_strategy1_correctness : functional_queue_strategy1.
  LLM_pre_process ltac:(lia || int_auto).
  Intros; subst; Intros; try cancel; try (split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto]).
Qed.
