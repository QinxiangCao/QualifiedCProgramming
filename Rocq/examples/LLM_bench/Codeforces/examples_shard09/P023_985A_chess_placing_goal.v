From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P023_985A_chess_placing_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i64)%ctype :=
  fun F =>
ALL (positions: (@list Z)),
HoareFun ([ * i32; i32], i64)%ctype
  (fun '((_ as p), (_ as half)) =>
  (“ (2 <= (2 * half )) ”
  &&  “ ((2 * half ) <= 100) ”
  &&  “ (Pre (2 * half ) positions ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half )))) ”
  &&  “ (half = ((@Zlength Z) (positions))) ”
  &&  (IntArray.full p half positions )))
  (fun '((_ as p), (_ as half)) retval =>
  (EX (p_after: (@list Z)) ,
  “ (Spec (2 * half ) positions retval ) ”
  &&  “ (Permutation positions p_after ) ”
  &&  (IntArray.full p half p_after )))
  F.
End solver.
Module iabs.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ ((-100) <= x) ”
  &&  “ (x <= 100) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Z.abs (x))) ”
  &&  emp))
  F.
End iabs.
Module quicksort.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (mono_nondec l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End quicksort.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module iabs.
Definition default : Assertion :=
  func_ptr_spec ( &( "iabs" ) ) Specs.iabs.default.
End iabs.
Module quicksort.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End quicksort.
End FnPtrSpec.

(*----- Function iabs -----*)

Definition iabs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (x <> (INT_MIN)) ”
.

Definition iabs_safety_wit_2 :=
forall (x: Z)  (PreH1 : ((-100) <= x)) (PreH2 : (x <= 100)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition iabs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)),
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)),
  TT && emp 
|--
  “ ((-x) = (Z.abs (x))) ”
  &&  emp
).

Definition iabs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)),
  ((-x) = (Z.abs (x)))
.

Definition iabs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)),
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)),
  TT && emp 
|--
  “ (x = (Z.abs (x))) ”
  &&  emp
).

Definition iabs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : ((-100) <= x)) (PreH3 : (x <= 100)),
  (x = (Z.abs (x)))
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (l1: (@list Z))  (PreH1 : (Permutation positions l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half ))))) (PreH7 : (half = ((@Zlength Z) (positions)))),
  ((( &( "even" ) )) # Int64  |->_)
  **  ((( &( "odd" ) )) # Int64  |-> 0)
  **  (IntArray.full p half l1 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (l1: (@list Z))  (PreH1 : (Permutation positions l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half ))))) (PreH7 : (half = ((@Zlength Z) (positions)))),
  ((( &( "odd" ) )) # Int64  |->_)
  **  (IntArray.full p half l1 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (l1: (@list Z))  (PreH1 : (Permutation positions l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half ))))) (PreH7 : (half = ((@Zlength Z) (positions)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "even" ) )) # Int64  |-> 0)
  **  ((( &( "odd" ) )) # Int64  |-> 0)
  **  (IntArray.full p half l1 )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
(
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> odd)
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((odd + retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (odd + retval )) ”
) \/
(
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> odd)
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((odd + retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (odd + retval )) ”
).

Definition solver_safety_wit_4_split_goal_1 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> odd)
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((odd + retval ) <= INT64_MAX) ”
.

Definition solver_safety_wit_4_split_goal_2 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> odd)
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((INT64_MIN) <= (odd + retval )) ”
.

Definition solver_safety_wit_5 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half ))) (PreH3 : ((2 * half ) <= 100)) (PreH4 : (Pre (2 * half ) positions )) (PreH5 : (half = ((@Zlength Z) (positions)))) (PreH6 : (((@Zlength Z) (sorted)) = half)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH8 : (Permutation positions sorted )) (PreH9 : (mono_nondec sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= half)) (PreH12 : (0 <= odd)) (PreH13 : (odd <= (100 * i ))) (PreH14 : (0 <= even)) (PreH15 : (even <= (100 * i ))) (PreH16 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> odd)
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ (((Znth i sorted 0) - ((2 * i ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i sorted 0) - ((2 * i ) + 1 ) )) ”
.

Definition solver_safety_wit_6 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half ))) (PreH3 : ((2 * half ) <= 100)) (PreH4 : (Pre (2 * half ) positions )) (PreH5 : (half = ((@Zlength Z) (positions)))) (PreH6 : (((@Zlength Z) (sorted)) = half)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH8 : (Permutation positions sorted )) (PreH9 : (mono_nondec sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= half)) (PreH12 : (0 <= odd)) (PreH13 : (odd <= (100 * i ))) (PreH14 : (0 <= even)) (PreH15 : (even <= (100 * i ))) (PreH16 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> odd)
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half ))) (PreH3 : ((2 * half ) <= 100)) (PreH4 : (Pre (2 * half ) positions )) (PreH5 : (half = ((@Zlength Z) (positions)))) (PreH6 : (((@Zlength Z) (sorted)) = half)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH8 : (Permutation positions sorted )) (PreH9 : (mono_nondec sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= half)) (PreH12 : (0 <= odd)) (PreH13 : (odd <= (100 * i ))) (PreH14 : (0 <= even)) (PreH15 : (even <= (100 * i ))) (PreH16 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> odd)
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition solver_safety_wit_8 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half ))) (PreH3 : ((2 * half ) <= 100)) (PreH4 : (Pre (2 * half ) positions )) (PreH5 : (half = ((@Zlength Z) (positions)))) (PreH6 : (((@Zlength Z) (sorted)) = half)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH8 : (Permutation positions sorted )) (PreH9 : (mono_nondec sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= half)) (PreH12 : (0 <= odd)) (PreH13 : (odd <= (100 * i ))) (PreH14 : (0 <= even)) (PreH15 : (even <= (100 * i ))) (PreH16 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> odd)
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_9 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half ))) (PreH3 : ((2 * half ) <= 100)) (PreH4 : (Pre (2 * half ) positions )) (PreH5 : (half = ((@Zlength Z) (positions)))) (PreH6 : (((@Zlength Z) (sorted)) = half)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH8 : (Permutation positions sorted )) (PreH9 : (mono_nondec sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= half)) (PreH12 : (0 <= odd)) (PreH13 : (odd <= (100 * i ))) (PreH14 : (0 <= even)) (PreH15 : (even <= (100 * i ))) (PreH16 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> odd)
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
(
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((even + retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (even + retval_2 )) ”
) \/
(
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((even + retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (even + retval_2 )) ”
).

Definition solver_safety_wit_10_split_goal_1 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((even + retval_2 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_10_split_goal_2 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((INT64_MIN) <= (even + retval_2 )) ”
.

Definition solver_safety_wit_11 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ (((Znth i sorted 0) - ((2 * i ) + 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i sorted 0) - ((2 * i ) + 2 ) )) ”
.

Definition solver_safety_wit_12 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ (((2 * i ) + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 2 )) ”
.

Definition solver_safety_wit_13 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition solver_safety_wit_14 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_15 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> even)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_16 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> (even + retval_2 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "half" ) )) # Int  |-> half)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "odd" ) )) # Int64  |-> (odd + retval ))
  **  ((( &( "even" ) )) # Int64  |-> (even + retval_2 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (positions: (@list Z)) (p: Z) (half: Z) (l1: (@list Z))  (PreH1 : (Permutation positions l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half ))))) (PreH7 : (half = ((@Zlength Z) (positions)))),
  (IntArray.full p half l1 )
|--
  EX (sorted: (@list Z)) ,
  “ (2 <= (2 * half )) ”
  &&  “ ((2 * half ) <= 100) ”
  &&  “ (Pre (2 * half ) positions ) ”
  &&  “ (half = ((@Zlength Z) (positions))) ”
  &&  “ (((@Zlength Z) (sorted)) = half) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half )))) ”
  &&  “ (Permutation positions sorted ) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= half) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (100 * 0 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (100 * 0 )) ”
  &&  “ (ChessCostPrefix sorted 0 0 0 ) ”
  &&  (IntArray.full p half sorted )
) \/
(
forall (positions: (@list Z)) (half: Z) (l1: (@list Z))  (PreH1 : (Permutation positions l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half ))))) (PreH7 : (half = ((@Zlength Z) (positions)))),
  TT && emp 
|--
  “ (ChessCostPrefix l1 0 0 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k l1 0)) /\ ((Znth k l1 0) <= (2 * half )))) ”
  &&  “ (((@Zlength Z) (l1)) = half) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (positions: (@list Z)) (half: Z) (l1: (@list Z))  (PreH1 : (Permutation positions l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half ))))) (PreH7 : (half = ((@Zlength Z) (positions)))),
  (ChessCostPrefix l1 0 0 0 )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (positions: (@list Z)) (half: Z) (l1: (@list Z))  (PreH1 : (Permutation positions l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half ))))) (PreH7 : (half = ((@Zlength Z) (positions)))),
  forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k l1 0)) /\ ((Znth k l1 0) <= (2 * half ))))
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (positions: (@list Z)) (half: Z) (l1: (@list Z))  (PreH1 : (Permutation positions l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half ))))) (PreH7 : (half = ((@Zlength Z) (positions)))),
  (((@Zlength Z) (l1)) = half)
.

Definition solver_entail_wit_2 :=
(
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (2 <= (2 * half )) ”
  &&  “ ((2 * half ) <= 100) ”
  &&  “ (Pre (2 * half ) positions ) ”
  &&  “ (half = ((@Zlength Z) (positions))) ”
  &&  “ (((@Zlength Z) (sorted_2)) = half) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted_2 0)) /\ ((Znth k sorted_2 0) <= (2 * half )))) ”
  &&  “ (Permutation positions sorted_2 ) ”
  &&  “ (mono_nondec sorted_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= half) ”
  &&  “ (0 <= (odd + retval )) ”
  &&  “ ((odd + retval ) <= (100 * (i + 1 ) )) ”
  &&  “ (0 <= (even + retval_2 )) ”
  &&  “ ((even + retval_2 ) <= (100 * (i + 1 ) )) ”
  &&  “ (ChessCostPrefix sorted_2 (i + 1 ) (odd + retval ) (even + retval_2 ) ) ”
  &&  (IntArray.full p half sorted_2 )
) \/
(
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  TT && emp 
|--
  “ (ChessCostPrefix sorted (i + 1 ) (odd + retval ) (even + retval_2 ) ) ”
  &&  “ ((even + retval_2 ) <= (100 * (i + 1 ) )) ”
  &&  “ (0 <= (even + retval_2 )) ”
  &&  “ ((odd + retval ) <= (100 * (i + 1 ) )) ”
  &&  “ (0 <= (odd + retval )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (ChessCostPrefix sorted (i + 1 ) (odd + retval ) (even + retval_2 ) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  ((even + retval_2 ) <= (100 * (i + 1 ) ))
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (0 <= (even + retval_2 ))
.

Definition solver_entail_wit_2_split_goal_4 :=
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  ((odd + retval ) <= (100 * (i + 1 ) ))
.

Definition solver_entail_wit_2_split_goal_5 :=
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 2 ) ))))) (PreH2 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH3 : (i < half)) (PreH4 : (2 <= (2 * half ))) (PreH5 : ((2 * half ) <= 100)) (PreH6 : (Pre (2 * half ) positions )) (PreH7 : (half = ((@Zlength Z) (positions)))) (PreH8 : (((@Zlength Z) (sorted)) = half)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH10 : (Permutation positions sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (0 <= i)) (PreH13 : (i <= half)) (PreH14 : (0 <= odd)) (PreH15 : (odd <= (100 * i ))) (PreH16 : (0 <= even)) (PreH17 : (even <= (100 * i ))) (PreH18 : (ChessCostPrefix sorted i odd even )),
  (0 <= (odd + retval ))
.

Definition solver_return_wit_1 :=
(
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (odd < even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
|--
  EX (p_after: (@list Z)) ,
  “ (Spec (2 * half ) positions odd ) ”
  &&  “ (Permutation positions p_after ) ”
  &&  (IntArray.full p half p_after )
) \/
(
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (odd < even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  TT && emp 
|--
  “ (Spec (2 * half ) positions odd ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (odd < even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (Spec (2 * half ) positions odd )
.

Definition solver_return_wit_2 :=
(
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (odd >= even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
|--
  EX (p_after: (@list Z)) ,
  “ (Spec (2 * half ) positions even ) ”
  &&  “ (Permutation positions p_after ) ”
  &&  (IntArray.full p half p_after )
) \/
(
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (odd >= even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  TT && emp 
|--
  “ (Spec (2 * half ) positions even ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (positions: (@list Z)) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (odd >= even)) (PreH2 : (i >= half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (Spec (2 * half ) positions even )
.

Definition solver_partial_solve_wit_1 :=
forall (positions: (@list Z)) (p: Z) (half: Z)  (PreH1 : (2 <= (2 * half ))) (PreH2 : ((2 * half ) <= 100)) (PreH3 : (Pre (2 * half ) positions )) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half ))))) (PreH5 : (half = ((@Zlength Z) (positions)))),
  (IntArray.full p half positions )
|--
  “ (0 <= half) ”
  &&  “ (half <= 50000) ”
  &&  “ (2 <= (2 * half )) ”
  &&  “ ((2 * half ) <= 100) ”
  &&  “ (Pre (2 * half ) positions ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < half)) -> ((1 <= (Znth i positions 0)) /\ ((Znth i positions 0) <= (2 * half )))) ”
  &&  “ (half = ((@Zlength Z) (positions))) ”
  &&  (IntArray.full p half positions )
.

Definition solver_partial_solve_wit_2 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half ))) (PreH3 : ((2 * half ) <= 100)) (PreH4 : (Pre (2 * half ) positions )) (PreH5 : (half = ((@Zlength Z) (positions)))) (PreH6 : (((@Zlength Z) (sorted)) = half)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH8 : (Permutation positions sorted )) (PreH9 : (mono_nondec sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= half)) (PreH12 : (0 <= odd)) (PreH13 : (odd <= (100 * i ))) (PreH14 : (0 <= even)) (PreH15 : (even <= (100 * i ))) (PreH16 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
|--
  “ (i < half) ”
  &&  “ (2 <= (2 * half )) ”
  &&  “ ((2 * half ) <= 100) ”
  &&  “ (Pre (2 * half ) positions ) ”
  &&  “ (half = ((@Zlength Z) (positions))) ”
  &&  “ (((@Zlength Z) (sorted)) = half) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half )))) ”
  &&  “ (Permutation positions sorted ) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= half) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= (100 * i )) ”
  &&  “ (0 <= even) ”
  &&  “ (even <= (100 * i )) ”
  &&  “ (ChessCostPrefix sorted i odd even ) ”
  &&  (((p + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i p i 0 half sorted )
.

Definition solver_partial_solve_wit_3 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z)  (PreH1 : (i < half)) (PreH2 : (2 <= (2 * half ))) (PreH3 : ((2 * half ) <= 100)) (PreH4 : (Pre (2 * half ) positions )) (PreH5 : (half = ((@Zlength Z) (positions)))) (PreH6 : (((@Zlength Z) (sorted)) = half)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH8 : (Permutation positions sorted )) (PreH9 : (mono_nondec sorted )) (PreH10 : (0 <= i)) (PreH11 : (i <= half)) (PreH12 : (0 <= odd)) (PreH13 : (odd <= (100 * i ))) (PreH14 : (0 <= even)) (PreH15 : (even <= (100 * i ))) (PreH16 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
|--
  “ ((-100) <= ((Znth i sorted 0) - ((2 * i ) + 1 ) )) ”
  &&  “ (((Znth i sorted 0) - ((2 * i ) + 1 ) ) <= 100) ”
  &&  “ (i < half) ”
  &&  “ (2 <= (2 * half )) ”
  &&  “ ((2 * half ) <= 100) ”
  &&  “ (Pre (2 * half ) positions ) ”
  &&  “ (half = ((@Zlength Z) (positions))) ”
  &&  “ (((@Zlength Z) (sorted)) = half) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half )))) ”
  &&  “ (Permutation positions sorted ) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= half) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= (100 * i )) ”
  &&  “ (0 <= even) ”
  &&  “ (even <= (100 * i )) ”
  &&  “ (ChessCostPrefix sorted i odd even ) ”
  &&  (IntArray.full p half sorted )
.

Definition solver_partial_solve_wit_4 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
|--
  “ (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) )))) ”
  &&  “ (i < half) ”
  &&  “ (2 <= (2 * half )) ”
  &&  “ ((2 * half ) <= 100) ”
  &&  “ (Pre (2 * half ) positions ) ”
  &&  “ (half = ((@Zlength Z) (positions))) ”
  &&  “ (((@Zlength Z) (sorted)) = half) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half )))) ”
  &&  “ (Permutation positions sorted ) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= half) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= (100 * i )) ”
  &&  “ (0 <= even) ”
  &&  “ (even <= (100 * i )) ”
  &&  “ (ChessCostPrefix sorted i odd even ) ”
  &&  (((p + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i p i 0 half sorted )
.

Definition solver_partial_solve_wit_5 :=
forall (positions: (@list Z)) (p: Z) (half: Z) (sorted: (@list Z)) (i: Z) (odd: Z) (even: Z) (retval: Z)  (PreH1 : (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) ))))) (PreH2 : (i < half)) (PreH3 : (2 <= (2 * half ))) (PreH4 : ((2 * half ) <= 100)) (PreH5 : (Pre (2 * half ) positions )) (PreH6 : (half = ((@Zlength Z) (positions)))) (PreH7 : (((@Zlength Z) (sorted)) = half)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half ))))) (PreH9 : (Permutation positions sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= i)) (PreH12 : (i <= half)) (PreH13 : (0 <= odd)) (PreH14 : (odd <= (100 * i ))) (PreH15 : (0 <= even)) (PreH16 : (even <= (100 * i ))) (PreH17 : (ChessCostPrefix sorted i odd even )),
  (IntArray.full p half sorted )
|--
  “ ((-100) <= ((Znth i sorted 0) - ((2 * i ) + 2 ) )) ”
  &&  “ (((Znth i sorted 0) - ((2 * i ) + 2 ) ) <= 100) ”
  &&  “ (retval = (Z.abs (((Znth i sorted 0) - ((2 * i ) + 1 ) )))) ”
  &&  “ (i < half) ”
  &&  “ (2 <= (2 * half )) ”
  &&  “ ((2 * half ) <= 100) ”
  &&  “ (Pre (2 * half ) positions ) ”
  &&  “ (half = ((@Zlength Z) (positions))) ”
  &&  “ (((@Zlength Z) (sorted)) = half) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < half)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= (2 * half )))) ”
  &&  “ (Permutation positions sorted ) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= half) ”
  &&  “ (0 <= odd) ”
  &&  “ (odd <= (100 * i )) ”
  &&  “ (0 <= even) ”
  &&  “ (even <= (100 * i )) ”
  &&  “ (ChessCostPrefix sorted i odd even ) ”
  &&  (IntArray.full p half sorted )
.

Module Type VC_Correct.


Axiom proof_of_iabs_safety_wit_1 : iabs_safety_wit_1.
Axiom proof_of_iabs_safety_wit_2 : iabs_safety_wit_2.
Axiom proof_of_iabs_return_wit_1 : iabs_return_wit_1.
Axiom proof_of_iabs_return_wit_2 : iabs_return_wit_2.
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
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.

End VC_Correct.
