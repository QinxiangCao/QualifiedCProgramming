From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P029_817A_treasure_hunt_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64; i64; i64], i32)%ctype :=
  fun F =>
HoareFun ([i64; i64; i64; i64; i64; i64], i32)%ctype
  (fun '((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), ((_ as x), (_ as y)))))) =>
  (“ ((-100000) <= x1) ”
  &&  “ (x1 <= 100000) ”
  &&  “ ((-100000) <= y1) ”
  &&  “ (y1 <= 100000) ”
  &&  “ ((-100000) <= x2) ”
  &&  “ (x2 <= 100000) ”
  &&  “ ((-100000) <= y2) ”
  &&  “ (y2 <= 100000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  emp))
  (fun '((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), ((_ as x), (_ as y)))))) retval =>
  (“ (Spec x1 y1 x2 y2 x y retval ) ”
  &&  emp))
  F.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (x1 >= x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |->_)
  **  ((( &( "dx" ) )) # Int64  |->_)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ ((x1 - x2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (x1 - x2 )) ”
.

Definition solver_safety_wit_2 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (x1 < x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |->_)
  **  ((( &( "dx" ) )) # Int64  |->_)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ ((x2 - x1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (x2 - x1 )) ”
.

Definition solver_safety_wit_3 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (y1 >= y2)) (PreH2 : ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "dy" ) )) # Int64  |->_)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ ((y1 - y2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (y1 - y2 )) ”
.

Definition solver_safety_wit_4 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (y1 < y2)) (PreH2 : ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "dy" ) )) # Int64  |->_)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ ((y2 - y1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (y2 - y1 )) ”
.

Definition solver_safety_wit_5 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (((AbsDiff (x1) (x2)) <> (INT64_MIN)) \/ (x <> (-1))) ”
  &&  “ (x <> 0) ”
.

Definition solver_safety_wit_6 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH2 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (((AbsDiff (y1) (y2)) <> (INT64_MIN)) \/ (y <> (-1))) ”
  &&  “ (y <> 0) ”
.

Definition solver_safety_wit_8 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH2 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (x1) (x2)) % ( x ) ) <> 0)) (PreH2 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) <> 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ ((((AbsDiff (y1) (y2)) ÷ y ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_12 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (((AbsDiff (y1) (y2)) <> (INT64_MIN)) \/ (y <> (-1))) ”
  &&  “ (y <> 0) ”
.

Definition solver_safety_wit_13 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ ((((AbsDiff (x1) (x2)) ÷ x ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_14 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (((AbsDiff (x1) (x2)) <> (INT64_MIN)) \/ (x <> (-1))) ”
  &&  “ (x <> 0) ”
.

Definition solver_safety_wit_15 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_16 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
  **  ((( &( "y2" ) )) # Int64  |-> y2)
  **  ((( &( "y1" ) )) # Int64  |-> y1)
  **  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
  **  ((( &( "x2" ) )) # Int64  |-> x2)
  **  ((( &( "x1" ) )) # Int64  |-> x1)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_entail_wit_1_1 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (x1 >= x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((( &( "dx" ) )) # Int64  |-> (x1 - x2 ))
|--
  “ ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2))) ”
  &&  “ ((-100000) <= x1) ”
  &&  “ (x1 <= 100000) ”
  &&  “ ((-100000) <= y1) ”
  &&  “ (y1 <= 100000) ”
  &&  “ ((-100000) <= x2) ”
  &&  “ (x2 <= 100000) ”
  &&  “ ((-100000) <= y2) ”
  &&  “ (y2 <= 100000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (x1 >= x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  TT && emp 
|--
  “ ((x1 - x2 ) = (AbsDiff (x1) (x2))) ”
  &&  emp
).

Definition solver_entail_wit_1_1_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (x1 >= x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((x1 - x2 ) = (AbsDiff (x1) (x2)))
.

Definition solver_entail_wit_1_2 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (x1 < x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((( &( "dx" ) )) # Int64  |-> (x2 - x1 ))
|--
  “ ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2))) ”
  &&  “ ((-100000) <= x1) ”
  &&  “ (x1 <= 100000) ”
  &&  “ ((-100000) <= y1) ”
  &&  “ (y1 <= 100000) ”
  &&  “ ((-100000) <= x2) ”
  &&  “ (x2 <= 100000) ”
  &&  “ ((-100000) <= y2) ”
  &&  “ (y2 <= 100000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  ((( &( "dx" ) )) # Int64  |-> (AbsDiff (x1) (x2)))
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (x1 < x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  TT && emp 
|--
  “ ((x2 - x1 ) = (AbsDiff (x1) (x2))) ”
  &&  emp
).

Definition solver_entail_wit_1_2_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (x1 < x2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((x2 - x1 ) = (AbsDiff (x1) (x2)))
.

Definition solver_entail_wit_2_1 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (y1 >= y2)) (PreH2 : ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (y1 - y2 ))
|--
  “ ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2))) ”
  &&  “ ((-100000) <= x1) ”
  &&  “ (x1 <= 100000) ”
  &&  “ ((-100000) <= y1) ”
  &&  “ (y1 <= 100000) ”
  &&  “ ((-100000) <= x2) ”
  &&  “ (x2 <= 100000) ”
  &&  “ ((-100000) <= y2) ”
  &&  “ (y2 <= 100000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (y1 >= y2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  TT && emp 
|--
  “ ((y1 - y2 ) = (AbsDiff (y1) (y2))) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (y1 >= y2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((y1 - y2 ) = (AbsDiff (y1) (y2)))
.

Definition solver_entail_wit_2_2 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (y1 < y2)) (PreH2 : ((AbsDiff (x1) (x2)) = (AbsDiff (x1) (x2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  ((( &( "dy" ) )) # Int64  |-> (y2 - y1 ))
|--
  “ ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2))) ”
  &&  “ ((-100000) <= x1) ”
  &&  “ (x1 <= 100000) ”
  &&  “ ((-100000) <= y1) ”
  &&  “ (y1 <= 100000) ”
  &&  “ ((-100000) <= x2) ”
  &&  “ (x2 <= 100000) ”
  &&  “ ((-100000) <= y2) ”
  &&  “ (y2 <= 100000) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  ((( &( "dy" ) )) # Int64  |-> (AbsDiff (y1) (y2)))
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (y1 < y2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  TT && emp 
|--
  “ ((y2 - y1 ) = (AbsDiff (y1) (y2))) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (y1 < y2)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  ((y2 - y1 ) = (AbsDiff (y1) (y2)))
.

Definition solver_return_wit_1 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : ((((AbsDiff (x1) (x2)) ÷ x ) % ( 2 ) ) <> (((AbsDiff (y1) (y2)) ÷ y ) % ( 2 ) ))) (PreH2 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH3 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH4 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH5 : ((-100000) <= x1)) (PreH6 : (x1 <= 100000)) (PreH7 : ((-100000) <= y1)) (PreH8 : (y1 <= 100000)) (PreH9 : ((-100000) <= x2)) (PreH10 : (x2 <= 100000)) (PreH11 : ((-100000) <= y2)) (PreH12 : (y2 <= 100000)) (PreH13 : (1 <= x)) (PreH14 : (x <= 100000)) (PreH15 : (1 <= y)) (PreH16 : (y <= 100000)),
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 0 ) ”
  &&  emp
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : ((((AbsDiff (x1) (x2)) ÷ x ) % ( 2 ) ) <> (((AbsDiff (y1) (y2)) ÷ y ) % ( 2 ) ))) (PreH2 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH3 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 0 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : ((((AbsDiff (x1) (x2)) ÷ x ) % ( 2 ) ) <> (((AbsDiff (y1) (y2)) ÷ y ) % ( 2 ) ))) (PreH2 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH3 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  (Spec x1 y1 x2 y2 x y 0 )
.

Definition solver_return_wit_2 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : ((((AbsDiff (x1) (x2)) ÷ x ) % ( 2 ) ) = (((AbsDiff (y1) (y2)) ÷ y ) % ( 2 ) ))) (PreH2 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH3 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH4 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH5 : ((-100000) <= x1)) (PreH6 : (x1 <= 100000)) (PreH7 : ((-100000) <= y1)) (PreH8 : (y1 <= 100000)) (PreH9 : ((-100000) <= x2)) (PreH10 : (x2 <= 100000)) (PreH11 : ((-100000) <= y2)) (PreH12 : (y2 <= 100000)) (PreH13 : (1 <= x)) (PreH14 : (x <= 100000)) (PreH15 : (1 <= y)) (PreH16 : (y <= 100000)),
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 1 ) ”
  &&  emp
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : ((((AbsDiff (x1) (x2)) ÷ x ) % ( 2 ) ) = (((AbsDiff (y1) (y2)) ÷ y ) % ( 2 ) ))) (PreH2 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH3 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 1 ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : ((((AbsDiff (x1) (x2)) ÷ x ) % ( 2 ) ) = (((AbsDiff (y1) (y2)) ÷ y ) % ( 2 ) ))) (PreH2 : (((AbsDiff (y1) (y2)) % ( y ) ) = 0)) (PreH3 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  (Spec x1 y1 x2 y2 x y 1 )
.

Definition solver_return_wit_3 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (x1) (x2)) % ( x ) ) <> 0)) (PreH2 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 0 ) ”
  &&  emp
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (x1) (x2)) % ( x ) ) <> 0)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 0 ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (x1) (x2)) % ( x ) ) <> 0)) (PreH2 : ((-100000) <= x1)) (PreH3 : (x1 <= 100000)) (PreH4 : ((-100000) <= y1)) (PreH5 : (y1 <= 100000)) (PreH6 : ((-100000) <= x2)) (PreH7 : (x2 <= 100000)) (PreH8 : ((-100000) <= y2)) (PreH9 : (y2 <= 100000)) (PreH10 : (1 <= x)) (PreH11 : (x <= 100000)) (PreH12 : (1 <= y)) (PreH13 : (y <= 100000)),
  (Spec x1 y1 x2 y2 x y 0 )
.

Definition solver_return_wit_4 :=
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) <> 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((AbsDiff (y1) (y2)) = (AbsDiff (y1) (y2)))) (PreH4 : ((-100000) <= x1)) (PreH5 : (x1 <= 100000)) (PreH6 : ((-100000) <= y1)) (PreH7 : (y1 <= 100000)) (PreH8 : ((-100000) <= x2)) (PreH9 : (x2 <= 100000)) (PreH10 : ((-100000) <= y2)) (PreH11 : (y2 <= 100000)) (PreH12 : (1 <= x)) (PreH13 : (x <= 100000)) (PreH14 : (1 <= y)) (PreH15 : (y <= 100000)),
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 0 ) ”
  &&  emp
) \/
(
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) <> 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  TT && emp 
|--
  “ (Spec x1 y1 x2 y2 x y 0 ) ”
  &&  emp
).

Definition solver_return_wit_4_split_goal_1 :=
forall (x1: Z) (y1: Z) (x2: Z) (y2: Z) (x: Z) (y: Z)  (PreH1 : (((AbsDiff (y1) (y2)) % ( y ) ) <> 0)) (PreH2 : (((AbsDiff (x1) (x2)) % ( x ) ) = 0)) (PreH3 : ((-100000) <= x1)) (PreH4 : (x1 <= 100000)) (PreH5 : ((-100000) <= y1)) (PreH6 : (y1 <= 100000)) (PreH7 : ((-100000) <= x2)) (PreH8 : (x2 <= 100000)) (PreH9 : ((-100000) <= y2)) (PreH10 : (y2 <= 100000)) (PreH11 : (1 <= x)) (PreH12 : (x <= 100000)) (PreH13 : (1 <= y)) (PreH14 : (y <= 100000)),
  (Spec x1 y1 x2 y2 x y 0 )
.

Module Type VC_Correct.


Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_entail_wit_1_1 : solver_entail_wit_1_1.
Axiom proof_of_solver_entail_wit_1_2 : solver_entail_wit_1_2.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.

End VC_Correct.
