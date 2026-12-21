From Stdlib Require Import ZArith Bool List String Psatz.
From SimpleC.SL Require Import SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
From SimpleC.EE.QCP_demos_tutorial Require Import pos_int_pair_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_lib.
Module Export StrategyPredicates := pos_int_pair_c_program.RecordPredicates(naive_C_Rules).
Local Open Scope Z_scope.
Local Open Scope sac_scope.
Local Open Scope string.

Definition pos_int_pair_strategy0 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair_y_only p x y))
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (v = x) ”) &&
      emp -*
      TT &&
      emp **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a"))) v))
      ).

Definition pos_int_pair_strategy1 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair_x_only p x y))
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (v = y) ”) &&
      emp -*
      TT &&
      emp **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b"))) v))
      ).

Definition pos_int_pair_strategy2 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair_y_only p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((poly_undef_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a")))))
    ).

Definition pos_int_pair_strategy3 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair_x_only p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((poly_undef_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b")))))
    ).

Definition pos_int_pair_strategy4 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a"))) x)) **
    ((store_pos_int_pair_y_only p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition pos_int_pair_strategy6 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b"))) y)) **
    ((store_pos_int_pair_x_only p x y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition pos_int_pair_strategy8 :=
  forall (y : Z) (x : Z) (p : Z),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (x >= 0) ”) &&
    (“ (y >= 0) ”) &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a"))) x)) **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b"))) y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition pos_int_pair_strategy9 :=
  forall (y : Z) (x : Z) (p : Z),
    TT &&
    (“ (x >= 0) ”) &&
    (“ (y >= 0) ”) &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a"))) x)) **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b"))) y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition pos_int_pair_strategy10 :=
  forall (x : Z) (p : Z) (y : Z),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (x >= 0) ”) &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition pos_int_pair_strategy11 :=
  forall (y : Z) (p : Z) (x : Z),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (y >= 0) ”) &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition pos_int_pair_strategy12 :=
  forall (x : Z) (p : Z) (y : Z),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (x <= (INT_MAX)) ”) &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition pos_int_pair_strategy13 :=
  forall (y : Z) (p : Z) (x : Z),
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    |--
    (
    TT &&
    (“ (y <= (INT_MAX)) ”) &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition pos_int_pair_strategy5 :=
  forall (x : Z) (p : Z) (y : Z) (x0 : Z),
    TT &&
    (“ (x >= 0) ”) &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a"))) x)) **
    ((store_pos_int_pair_y_only p x0 y))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition pos_int_pair_strategy7 :=
  forall (y : Z) (p : Z) (y0 : Z) (x : Z),
    TT &&
    (“ (y >= 0) ”) &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b"))) y)) **
    ((store_pos_int_pair_x_only p x y0))
    |--
    (
    TT &&
    emp **
    ((store_pos_int_pair p x y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type pos_int_pair_Strategy_Correct.

  Axiom pos_int_pair_strategy0_correctness : pos_int_pair_strategy0.
  Axiom pos_int_pair_strategy1_correctness : pos_int_pair_strategy1.
  Axiom pos_int_pair_strategy2_correctness : pos_int_pair_strategy2.
  Axiom pos_int_pair_strategy3_correctness : pos_int_pair_strategy3.
  Axiom pos_int_pair_strategy4_correctness : pos_int_pair_strategy4.
  Axiom pos_int_pair_strategy6_correctness : pos_int_pair_strategy6.
  Axiom pos_int_pair_strategy8_correctness : pos_int_pair_strategy8.
  Axiom pos_int_pair_strategy9_correctness : pos_int_pair_strategy9.
  Axiom pos_int_pair_strategy10_correctness : pos_int_pair_strategy10.
  Axiom pos_int_pair_strategy11_correctness : pos_int_pair_strategy11.
  Axiom pos_int_pair_strategy12_correctness : pos_int_pair_strategy12.
  Axiom pos_int_pair_strategy13_correctness : pos_int_pair_strategy13.
  Axiom pos_int_pair_strategy5_correctness : pos_int_pair_strategy5.
  Axiom pos_int_pair_strategy7_correctness : pos_int_pair_strategy7.

End pos_int_pair_Strategy_Correct.
