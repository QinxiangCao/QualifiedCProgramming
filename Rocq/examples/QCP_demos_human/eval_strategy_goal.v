From Stdlib Require Import ZArith Bool List String Psatz.
From SimpleC.SL Require Import SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
From SimpleC.EE.QCP_demos_human Require Import eval_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.eval_lib.
Module Export StrategyPredicates := eval_c_program.RecordPredicates(naive_C_Rules).
Local Open Scope Z_scope.
Local Open Scope sac_scope.
Local Open Scope string.

Definition eval_strategy0 :=
  forall (p : Z) (l0 : expr),
    TT &&
    emp **
    ((store_expr p l0))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l1 : expr),
      TT &&
      (“ (l0 = l1) ”) &&
      emp -*
      TT &&
      emp **
      ((store_expr p l1))
      ).

Definition eval_strategy1 :=
  forall (p : Z) (l0 : expr) (q0 : Z),
    TT &&
    emp **
    ((store_expr_aux p q0 l0))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l1 : expr) (q1 : Z),
      TT &&
      (“ (q0 = q1) ”) &&
      (“ (l0 = l1) ”) &&
      emp -*
      TT &&
      emp **
      ((store_expr_aux p q1 l1))
      ).

Module Type eval_Strategy_Correct.

  Axiom eval_strategy0_correctness : eval_strategy0.
  Axiom eval_strategy1_correctness : eval_strategy1.

End eval_Strategy_Correct.
