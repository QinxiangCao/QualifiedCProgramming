From AUXLib Require Import int_auto.
From SimpleC.Verification Require Import StrategyPrelude.
From SimpleC.EE.QCP_demos_human Require Import safeexecE_strategy_goal.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Local Open Scope sac.
Local Open Scope string.

Lemma safeexecE_strategy1_correctness : safeexecE_strategy1.
  LLM_pre_process ltac:(lia || int_auto).
Qed.
