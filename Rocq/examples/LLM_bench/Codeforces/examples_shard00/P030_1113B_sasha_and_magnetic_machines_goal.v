From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P030_1113B_sasha_and_magnetic_machines_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec values retval ) ”
  &&  (IntArray.full a n values )))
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
forall (values: (@list Z)) (a: Z) (n: Z)  (PreH1 : (2 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "mn" ) )) # Int  |-> 101)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z)  (PreH1 : (2 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  ((( &( "mn" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n values )
|--
  “ (101 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 101) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z)  (PreH1 : (2 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "mn" ) )) # Int  |-> 101)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * i ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 101)) (PreH12 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "mn" ) )) # Int  |-> mn)
|--
  “ ((sum + (Znth i values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + (Znth i values 0) )) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) < mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth i values 0) ))
  **  ((( &( "mn" ) )) # Int  |-> (Znth i values 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) < mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth i values 0) ))
  **  ((( &( "mn" ) )) # Int  |-> (Znth i values 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) >= mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth i values 0) ))
  **  ((( &( "mn" ) )) # Int  |-> mn)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) >= mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth i values 0) ))
  **  ((( &( "mn" ) )) # Int  |-> mn)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * i ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 101)) (PreH12 : (PrefixSummary values i sum mn )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> sum)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= sum)) (PreH15 : (SearchMinimum values sum mn i 2 answer )),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((Znth i values 0) <> (INT_MIN)) \/ (x <> (-1))) ”
  &&  “ (x <> 0) ”
.

Definition solver_safety_wit_12 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) )) ”
).

Definition solver_safety_wit_12_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_12_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) )) ”
.

Definition solver_safety_wit_13 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((mn * x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (mn * x )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((mn * x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (mn * x )) ”
).

Definition solver_safety_wit_13_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((mn * x ) <= INT_MAX) ”
.

Definition solver_safety_wit_13_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= (mn * x )) ”
.

Definition solver_safety_wit_14 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) )) ”
).

Definition solver_safety_wit_14_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_14_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= (((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) )) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((Znth i values 0) <> (INT_MIN)) \/ (x <> (-1))) ”
  &&  “ (x <> 0) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (((sum - (Znth i values 0) ) - mn ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((sum - (Znth i values 0) ) - mn )) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((sum - (Znth i values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum - (Znth i values 0) )) ”
.

Definition solver_safety_wit_18 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) < answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ))
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) < answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ))
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
).

Definition solver_safety_wit_18_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) < answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ))
|--
  “ ((x + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_18_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) < answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ))
|--
  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) < answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) >= answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) >= answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
).

Definition solver_safety_wit_20_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) >= answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((x + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_20_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) >= answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) >= answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
).

Definition solver_safety_wit_22_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((x + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_22_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) <> 0)),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x > (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x > (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z)  (PreH1 : (2 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (100 * 0 )) ”
  &&  “ (1 <= 101) ”
  &&  “ (101 <= 101) ”
  &&  “ (PrefixSummary values 0 0 101 ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z)  (PreH1 : (2 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  TT && emp 
|--
  “ (PrefixSummary values 0 0 101 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z)  (PreH1 : (2 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 100)))) (PreH4 : (n = ((@Zlength Z) (values)))),
  (PrefixSummary values 0 0 101 )
.

Definition solver_entail_wit_2_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) < mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (sum + (Znth i values 0) )) ”
  &&  “ ((sum + (Znth i values 0) ) <= (100 * (i + 1 ) )) ”
  &&  “ (1 <= (Znth i values 0)) ”
  &&  “ ((Znth i values 0) <= 101) ”
  &&  “ (PrefixSummary values (i + 1 ) (sum + (Znth i values 0) ) (Znth i values 0) ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) < mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  TT && emp 
|--
  “ (PrefixSummary values (i + 1 ) (sum + (Znth i values 0) ) (Znth i values 0) ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) < mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  (PrefixSummary values (i + 1 ) (sum + (Znth i values 0) ) (Znth i values 0) )
.

Definition solver_entail_wit_2_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) >= mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (sum + (Znth i values 0) )) ”
  &&  “ ((sum + (Znth i values 0) ) <= (100 * (i + 1 ) )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 101) ”
  &&  “ (PrefixSummary values (i + 1 ) (sum + (Znth i values 0) ) mn ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) >= mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  TT && emp 
|--
  “ (PrefixSummary values (i + 1 ) (sum + (Znth i values 0) ) mn ) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) >= mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  (PrefixSummary values (i + 1 ) (sum + (Znth i values 0) ) mn )
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * i ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 101)) (PreH12 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= sum) ”
  &&  “ (SearchMinimum values sum mn 0 2 sum ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * i ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 101)) (PreH12 : (PrefixSummary values i sum mn )),
  TT && emp 
|--
  “ (SearchMinimum values sum mn 0 2 sum ) ”
  &&  “ (mn <= 100) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * i ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 101)) (PreH12 : (PrefixSummary values i sum mn )),
  (SearchMinimum values sum mn 0 2 sum )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * i ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 101)) (PreH12 : (PrefixSummary values i sum mn )),
  (mn <= 100)
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * i ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 101)) (PreH12 : (PrefixSummary values i sum mn )),
  (PrefixSummary values n sum mn )
.

Definition solver_entail_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= sum)) (PreH15 : (SearchMinimum values sum mn i 2 answer )),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= ((Znth i values 0) + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= sum) ”
  &&  “ (SearchMinimum values sum mn i 2 answer ) ”
  &&  (IntArray.full a n values )
.

Definition solver_entail_wit_5_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) < answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (2 <= (x + 1 )) ”
  &&  “ ((x + 1 ) <= ((Znth i values 0) + 1 )) ”
  &&  “ (0 <= ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) )) ”
  &&  “ (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) <= sum) ”
  &&  “ (SearchMinimum values sum mn i (x + 1 ) ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) < answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  TT && emp 
|--
  “ (SearchMinimum values sum mn i (x + 1 ) ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) ) ”
  &&  “ (0 <= ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) )) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) < answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (SearchMinimum values sum mn i (x + 1 ) ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) )
.

Definition solver_entail_wit_5_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) < answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (0 <= ((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ))
.

Definition solver_entail_wit_5_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) >= answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (2 <= (x + 1 )) ”
  &&  “ ((x + 1 ) <= ((Znth i values 0) + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= sum) ”
  &&  “ (SearchMinimum values sum mn i (x + 1 ) answer ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) >= answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  TT && emp 
|--
  “ (SearchMinimum values sum mn i (x + 1 ) answer ) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (((((sum - (Znth i values 0) ) - mn ) + ((Znth i values 0) ÷ x ) ) + (mn * x ) ) >= answer)) (PreH2 : (x <= (Znth i values 0))) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (PrefixSummary values n sum mn )) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * n ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 100)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (2 <= x)) (PreH15 : (x <= ((Znth i values 0) + 1 ))) (PreH16 : (0 <= answer)) (PreH17 : (answer <= sum)) (PreH18 : (SearchMinimum values sum mn i x answer )) (PreH19 : (((Znth i values 0) % ( x ) ) = 0)),
  (SearchMinimum values sum mn i (x + 1 ) answer )
.

Definition solver_entail_wit_5_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) <> 0)),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (2 <= (x + 1 )) ”
  &&  “ ((x + 1 ) <= ((Znth i values 0) + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= sum) ”
  &&  “ (SearchMinimum values sum mn i (x + 1 ) answer ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) <> 0)),
  TT && emp 
|--
  “ (SearchMinimum values sum mn i (x + 1 ) answer ) ”
  &&  emp
).

Definition solver_entail_wit_5_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) <> 0)),
  (SearchMinimum values sum mn i (x + 1 ) answer )
.

Definition solver_entail_wit_6 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x > (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= sum) ”
  &&  “ (SearchMinimum values sum mn (i + 1 ) 2 answer ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x > (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )),
  TT && emp 
|--
  “ (SearchMinimum values sum mn (i + 1 ) 2 answer ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x > (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )),
  (SearchMinimum values sum mn (i + 1 ) 2 answer )
.

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= sum)) (PreH15 : (SearchMinimum values sum mn i 2 answer )),
  (IntArray.full a n values )
|--
  “ (Spec values answer ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= sum)) (PreH15 : (SearchMinimum values sum mn i 2 answer )),
  TT && emp 
|--
  “ (Spec values answer ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (mn: Z) (sum: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= sum)) (PreH15 : (SearchMinimum values sum mn i 2 answer )),
  (Spec values answer )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * i ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 101)) (PreH12 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
|--
  “ (i < n) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * i )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 101) ”
  &&  “ (PrefixSummary values i sum mn ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= sum)) (PreH9 : (sum <= (100 * i ))) (PreH10 : (1 <= mn)) (PreH11 : (mn <= 101)) (PreH12 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
|--
  “ (i < n) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * i )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 101) ”
  &&  “ (PrefixSummary values i sum mn ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum: Z) (mn: Z)  (PreH1 : ((Znth i values 0) < mn)) (PreH2 : (i < n)) (PreH3 : (2 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 50000)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= sum)) (PreH10 : (sum <= (100 * i ))) (PreH11 : (1 <= mn)) (PreH12 : (mn <= 101)) (PreH13 : (PrefixSummary values i sum mn )),
  (IntArray.full a n values )
|--
  “ ((Znth i values 0) < mn) ”
  &&  “ (i < n) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * i )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 101) ”
  &&  “ (PrefixSummary values i sum mn ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (2 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (PrefixSummary values n sum mn )) (PreH6 : (0 <= sum)) (PreH7 : (sum <= (100 * n ))) (PreH8 : (1 <= mn)) (PreH9 : (mn <= 100)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (2 <= x)) (PreH13 : (x <= ((Znth i values 0) + 1 ))) (PreH14 : (0 <= answer)) (PreH15 : (answer <= sum)) (PreH16 : (SearchMinimum values sum mn i x answer )),
  (IntArray.full a n values )
|--
  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (2 <= x) ”
  &&  “ (x <= ((Znth i values 0) + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= sum) ”
  &&  “ (SearchMinimum values sum mn i x answer ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )),
  (IntArray.full a n values )
|--
  “ (x <= (Znth i values 0)) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (2 <= x) ”
  &&  “ (x <= ((Znth i values 0) + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= sum) ”
  &&  “ (SearchMinimum values sum mn i x answer ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
|--
  “ (x <= (Znth i values 0)) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (2 <= x) ”
  &&  “ (x <= ((Znth i values 0) + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= sum) ”
  &&  “ (SearchMinimum values sum mn i x answer ) ”
  &&  “ (((Znth i values 0) % ( x ) ) = 0) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (mn: Z) (sum: Z) (i: Z) (x: Z) (answer: Z)  (PreH1 : (x <= (Znth i values 0))) (PreH2 : (2 <= ((@Zlength Z) (values)))) (PreH3 : (((@Zlength Z) (values)) <= 50000)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100)))) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (PrefixSummary values n sum mn )) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (100 * n ))) (PreH9 : (1 <= mn)) (PreH10 : (mn <= 100)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (2 <= x)) (PreH14 : (x <= ((Znth i values 0) + 1 ))) (PreH15 : (0 <= answer)) (PreH16 : (answer <= sum)) (PreH17 : (SearchMinimum values sum mn i x answer )) (PreH18 : (((Znth i values 0) % ( x ) ) = 0)),
  (IntArray.full a n values )
|--
  “ (x <= (Znth i values 0)) ”
  &&  “ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (values)))) -> ((1 <= (Znth k values 0)) /\ ((Znth k values 0) <= 100))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (PrefixSummary values n sum mn ) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (100 * n )) ”
  &&  “ (1 <= mn) ”
  &&  “ (mn <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (2 <= x) ”
  &&  “ (x <= ((Znth i values 0) + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= sum) ”
  &&  “ (SearchMinimum values sum mn i x answer ) ”
  &&  “ (((Znth i values 0) % ( x ) ) = 0) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i values 0))
  **  (IntArray.missing_i a i 0 n values )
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
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
