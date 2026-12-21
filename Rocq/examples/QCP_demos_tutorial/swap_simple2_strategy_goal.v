From Stdlib Require Import ZArith Bool List String Psatz.
From SimpleC.SL Require Import SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope list.
From SimpleC.EE.QCP_demos_tutorial Require Import swap_simple2_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.swap_simple1_lib.
Module Export StrategyPredicates := swap_simple2_c_program.RecordPredicates(naive_C_Rules).
Local Open Scope Z_scope.
Local Open Scope sac_scope.
Local Open Scope string.

Definition swap_simple2_strategy0 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((store_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b"))) y))
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (v = x) ”) &&
      emp -*
      TT &&
      emp **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a"))) v))
      ).

Definition swap_simple2_strategy1 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((store_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a"))) x))
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (v = y) ”) &&
      emp -*
      TT &&
      emp **
      ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b"))) v))
      ).

Definition swap_simple2_strategy2 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((store_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b"))) y))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((poly_undef_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a")))))
    ).

Definition swap_simple2_strategy3 :=
  forall (p : Z) (y : Z) (x : Z),
    TT &&
    emp **
    ((store_int_pair p x y))
    |--
    (
    TT &&
    emp **
    ((poly_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "a"))) x))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((poly_undef_store FET_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (p) (FET_struct "int_pair")) "b")))))
    ).

Module Type swap_simple2_Strategy_Correct.

  Axiom swap_simple2_strategy0_correctness : swap_simple2_strategy0.
  Axiom swap_simple2_strategy1_correctness : swap_simple2_strategy1.
  Axiom swap_simple2_strategy2_correctness : swap_simple2_strategy2.
  Axiom swap_simple2_strategy3_correctness : swap_simple2_strategy3.

End swap_simple2_Strategy_Correct.
