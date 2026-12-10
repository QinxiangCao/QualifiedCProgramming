From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P024_1102C_doors_breaking_and_repairing_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (durability: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as x), (_ as y)))) =>
  (“ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000))) ”
  &&  “ (n = ((@Zlength Z) (durability))) ”
  &&  (IntArray.full a n durability )))
  (fun '((_ as a), ((_ as n), ((_ as x), (_ as y)))) retval =>
  (“ (Spec x y durability retval ) ”
  &&  (IntArray.full a n durability )))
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
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z)  (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))),
  ((( &( "cnt" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full a n durability )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z)  (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cnt" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full a n durability )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ ((cnt + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))) (PreH10 : (x <= y)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full a n durability )
|--
  “ (((cnt + 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_6 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))) (PreH10 : (x <= y)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full a n durability )
|--
  “ ((cnt + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))) (PreH10 : (x <= y)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full a n durability )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))) (PreH10 : (x <= y)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full a n durability )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_9 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> (cnt + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> (cnt + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z)  (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))),
  (IntArray.full a n durability )
|--
  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000))) ”
  &&  “ (n = ((@Zlength Z) (durability))) ”
  &&  “ (x <= y) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = (WeakDoorCount (x) (((@sublist Z) (0) (0) (durability))))) ”
  &&  (IntArray.full a n durability )
) \/
(
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z)  (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))),
  TT && emp 
|--
  “ (0 = (WeakDoorCount (x) (((@sublist Z) (0) (0) (durability))))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z)  (PreH1 : (x <= y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))),
  (0 = (WeakDoorCount (x) (((@sublist Z) (0) (0) (durability)))))
.

Definition solver_entail_wit_2_1 :=
(
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
|--
  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000))) ”
  &&  “ (n = ((@Zlength Z) (durability))) ”
  &&  “ (x <= y) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (cnt + 1 )) ”
  &&  “ ((cnt + 1 ) <= (i + 1 )) ”
  &&  “ ((cnt + 1 ) = (WeakDoorCount (x) (((@sublist Z) (0) ((i + 1 )) (durability))))) ”
  &&  (IntArray.full a n durability )
) \/
(
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  TT && emp 
|--
  “ ((cnt + 1 ) = (WeakDoorCount (x) (((@sublist Z) (0) ((i + 1 )) (durability))))) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) <= x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  ((cnt + 1 ) = (WeakDoorCount (x) (((@sublist Z) (0) ((i + 1 )) (durability)))))
.

Definition solver_entail_wit_2_2 :=
(
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
|--
  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000))) ”
  &&  “ (n = ((@Zlength Z) (durability))) ”
  &&  “ (x <= y) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= (i + 1 )) ”
  &&  “ (cnt = (WeakDoorCount (x) (((@sublist Z) (0) ((i + 1 )) (durability))))) ”
  &&  (IntArray.full a n durability )
) \/
(
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  TT && emp 
|--
  “ (cnt = (WeakDoorCount (x) (((@sublist Z) (0) ((i + 1 )) (durability))))) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : ((Znth i durability 0) > x)) (PreH2 : (i < n)) (PreH3 : (1 <= x)) (PreH4 : (x <= 100000)) (PreH5 : (1 <= y)) (PreH6 : (y <= 100000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH10 : (n = ((@Zlength Z) (durability)))) (PreH11 : (x <= y)) (PreH12 : (0 <= i)) (PreH13 : (i <= n)) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= i)) (PreH16 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (cnt = (WeakDoorCount (x) (((@sublist Z) (0) ((i + 1 )) (durability)))))
.

Definition solver_return_wit_1 :=
(
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))) (PreH10 : (x <= y)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
|--
  “ (Spec x y durability ((cnt + 1 ) ÷ 2 ) ) ”
  &&  (IntArray.full a n durability )
) \/
(
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))) (PreH10 : (x <= y)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  TT && emp 
|--
  “ (Spec x y durability ((cnt + 1 ) ÷ 2 ) ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))) (PreH10 : (x <= y)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (Spec x y durability ((cnt + 1 ) ÷ 2 ) )
.

Definition solver_return_wit_2 :=
(
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z)  (PreH1 : (x > y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))),
  (IntArray.full a n durability )
|--
  “ (Spec x y durability n ) ”
  &&  (IntArray.full a n durability )
) \/
(
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z)  (PreH1 : (x > y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))),
  TT && emp 
|--
  “ (Spec x y durability n ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (durability: (@list Z)) (n: Z) (x: Z) (y: Z)  (PreH1 : (x > y)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i durability 0)) /\ ((Znth i durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))),
  (Spec x y durability n )
.

Definition solver_partial_solve_wit_1 :=
forall (durability: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (i: Z) (cnt: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= x)) (PreH3 : (x <= 100000)) (PreH4 : (1 <= y)) (PreH5 : (y <= 100000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000)))) (PreH9 : (n = ((@Zlength Z) (durability)))) (PreH10 : (x <= y)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= i)) (PreH15 : (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability)))))),
  (IntArray.full a n durability )
|--
  “ (i < n) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 100000) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= 100000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j durability 0)) /\ ((Znth j durability 0) <= 100000))) ”
  &&  “ (n = ((@Zlength Z) (durability))) ”
  &&  “ (x <= y) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= i) ”
  &&  “ (cnt = (WeakDoorCount (x) (((@sublist Z) (0) (i) (durability))))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i durability 0))
  **  (IntArray.missing_i a i 0 n durability )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
