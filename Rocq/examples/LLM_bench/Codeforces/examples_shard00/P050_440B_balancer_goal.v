From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64; i32], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32], i64)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 50000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (Pre values ) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full a n values )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec values retval ) ”
  &&  (Int64Array.full a n values )))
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
forall (values: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (Pre values )) (PreH5 : (n = ((@Zlength Z) (values)))),
  ((( &( "sum" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (Pre values )) (PreH5 : (n = ((@Zlength Z) (values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> (sum_2 + (Znth i values 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> (sum_2 + (Znth i values 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
|--
  “ ((sum_2 + (Znth i values 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (sum_2 + (Znth i values 0) )) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "balance" ) )) # Int64  |-> 0)
  **  ((( &( "target" ) )) # Int64  |-> (sum_2 ÷ n ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  ((( &( "balance" ) )) # Int64  |->_)
  **  ((( &( "target" ) )) # Int64  |-> (sum_2 ÷ n ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  ((( &( "target" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  (Int64Array.full a n values )
|--
  “ ((sum_2 <> (INT64_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int64  |-> 0)
  **  ((( &( "balance" ) )) # Int64  |-> 0)
  **  ((( &( "target" ) )) # Int64  |-> (sum_2 ÷ n ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  (Int64Array.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Z) (values)) = n)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (Pre values )) (PreH6 : (sum_2 = (ListLib.sum (values)))) (PreH7 : (0 <= sum_2)) (PreH8 : (sum_2 <= (1000000000 * n ))) (PreH9 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH10 : (0 <= target)) (PreH11 : (target <= 1000000000)) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (balance = (PrefixImbalance (values) (i)))) (PreH15 : (((-1000000000) * i ) <= balance)) (PreH16 : (balance <= (1000000000 * i ))) (PreH17 : (answer = (PrefixTransportCost (values) (i)))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= ((1000000000 * i ) * i ))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (Int64Array.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Z) (values)) = n)) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH5 : (Pre values )) (PreH6 : (sum_2 = (ListLib.sum (values)))) (PreH7 : (0 <= sum_2)) (PreH8 : (sum_2 <= (1000000000 * n ))) (PreH9 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH10 : (0 <= target)) (PreH11 : (target <= 1000000000)) (PreH12 : (0 <= i)) (PreH13 : (i <= (n - 1 ))) (PreH14 : (balance = (PrefixImbalance (values) (i)))) (PreH15 : (((-1000000000) * i ) <= balance)) (PreH16 : (balance <= (1000000000 * i ))) (PreH17 : (answer = (PrefixTransportCost (values) (i)))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= ((1000000000 * i ) * i ))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : (0 <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n ))) (PreH10 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH11 : (0 <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i ) <= balance)) (PreH17 : (balance <= (1000000000 * i ))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((balance + ((Znth i values 0) - target ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (balance + ((Znth i values 0) - target ) )) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : (0 <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n ))) (PreH10 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH11 : (0 <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i ) <= balance)) (PreH17 : (balance <= (1000000000 * i ))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> balance)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ (((Znth i values 0) - target ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i values 0) - target )) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) >= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i values 0) - target ) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((answer + (balance + ((Znth i values 0) - target ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + (balance + ((Znth i values 0) - target ) ) )) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i values 0) - target ) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((answer + (-(balance + ((Znth i values 0) - target ) )) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + (-(balance + ((Znth i values 0) - target ) )) )) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i values 0) - target ) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ ((balance + ((Znth i values 0) - target ) ) <> (INT64_MIN)) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : (0 <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n ))) (PreH10 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH11 : (0 <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i ) <= balance)) (PreH17 : (balance <= (1000000000 * i ))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i values 0) - target ) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i values 0) - target ) ))
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (-(balance + ((Znth i values 0) - target ) )) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i values 0) - target ) ))
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (-(balance + ((Znth i values 0) - target ) )) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) >= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i values 0) - target ) ))
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (balance + ((Znth i values 0) - target ) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) >= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum_2)
  **  ((( &( "target" ) )) # Int64  |-> target)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "balance" ) )) # Int64  |-> (balance + ((Znth i values 0) - target ) ))
  **  ((( &( "answer" ) )) # Int64  |-> (answer + (balance + ((Znth i values 0) - target ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (Pre values )) (PreH5 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full a n values )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (values)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (Pre values ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (ListLib.sum (((@sublist Z) (0) (0) (values))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (1000000000 * 0 )) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z)  (PreH1 : (1 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (Pre values )) (PreH5 : (n = ((@Zlength Z) (values)))),
  TT && emp 
|--
  “ (0 = (ListLib.sum (((@sublist Z) (0) (0) (values))))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z)  (PreH1 : (1 <= ((@Zlength Z) (values)))) (PreH2 : (((@Zlength Z) (values)) <= 50000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH4 : (Pre values )) (PreH5 : (n = ((@Zlength Z) (values)))),
  (0 = (ListLib.sum (((@sublist Z) (0) (0) (values)))))
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n values )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (values)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (Pre values ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((sum_2 + (Znth i values 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (values))))) ”
  &&  “ (0 <= (sum_2 + (Znth i values 0) )) ”
  &&  “ ((sum_2 + (Znth i values 0) ) <= (1000000000 * (i + 1 ) )) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  TT && emp 
|--
  “ ((sum_2 + (Znth i values 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (values))))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  ((sum_2 + (Znth i values 0) ) = (ListLib.sum (((@sublist Z) (0) ((i + 1 )) (values)))))
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n values )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (values)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (Pre values ) ”
  &&  “ (sum_2 = (ListLib.sum (values))) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (1000000000 * n )) ”
  &&  “ ((sum_2 ÷ n ) = ((ListLib.sum (values)) ÷ n )) ”
  &&  “ (0 <= (sum_2 ÷ n )) ”
  &&  “ ((sum_2 ÷ n ) <= 1000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (0 = (PrefixImbalance (values) (0))) ”
  &&  “ (((-1000000000) * 0 ) <= 0) ”
  &&  “ (0 <= (1000000000 * 0 )) ”
  &&  “ (0 = (PrefixTransportCost (values) (0))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((1000000000 * 0 ) * 0 )) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  TT && emp 
|--
  “ (0 = (PrefixTransportCost (values) (0))) ”
  &&  “ (0 = (PrefixImbalance (values) (0))) ”
  &&  “ ((sum_2 ÷ n ) <= 1000000000) ”
  &&  “ (0 <= (sum_2 ÷ n )) ”
  &&  “ ((sum_2 ÷ n ) = ((ListLib.sum (values)) ÷ n )) ”
  &&  “ (sum_2 = (ListLib.sum (values))) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (0 = (PrefixTransportCost (values) (0)))
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (0 = (PrefixImbalance (values) (0)))
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  ((sum_2 ÷ n ) <= 1000000000)
.

Definition solver_entail_wit_3_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (0 <= (sum_2 ÷ n ))
.

Definition solver_entail_wit_3_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  ((sum_2 ÷ n ) = ((ListLib.sum (values)) ÷ n ))
.

Definition solver_entail_wit_3_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (sum_2 = (ListLib.sum (values)))
.

Definition solver_entail_wit_4_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (values)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (Pre values ) ”
  &&  “ (sum_2 = (ListLib.sum (values))) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (1000000000 * n )) ”
  &&  “ (target = ((ListLib.sum (values)) ÷ n )) ”
  &&  “ (0 <= target) ”
  &&  “ (target <= 1000000000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ ((balance + ((Znth i values 0) - target ) ) = (PrefixImbalance (values) ((i + 1 )))) ”
  &&  “ (((-1000000000) * (i + 1 ) ) <= (balance + ((Znth i values 0) - target ) )) ”
  &&  “ ((balance + ((Znth i values 0) - target ) ) <= (1000000000 * (i + 1 ) )) ”
  &&  “ ((answer + (-(balance + ((Znth i values 0) - target ) )) ) = (PrefixTransportCost (values) ((i + 1 )))) ”
  &&  “ (0 <= (answer + (-(balance + ((Znth i values 0) - target ) )) )) ”
  &&  “ ((answer + (-(balance + ((Znth i values 0) - target ) )) ) <= ((1000000000 * (i + 1 ) ) * (i + 1 ) )) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  TT && emp 
|--
  “ ((answer + (-(balance + ((Znth i values 0) - target ) )) ) <= ((1000000000 * (i + 1 ) ) * (i + 1 ) )) ”
  &&  “ ((answer + (-(balance + ((Znth i values 0) - target ) )) ) = (PrefixTransportCost (values) ((i + 1 )))) ”
  &&  “ (((-1000000000) * (i + 1 ) ) <= (balance + ((Znth i values 0) - target ) )) ”
  &&  “ ((balance + ((Znth i values 0) - target ) ) = (PrefixImbalance (values) ((i + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  ((answer + (-(balance + ((Znth i values 0) - target ) )) ) <= ((1000000000 * (i + 1 ) ) * (i + 1 ) ))
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  ((answer + (-(balance + ((Znth i values 0) - target ) )) ) = (PrefixTransportCost (values) ((i + 1 ))))
.

Definition solver_entail_wit_4_1_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (((-1000000000) * (i + 1 ) ) <= (balance + ((Znth i values 0) - target ) ))
.

Definition solver_entail_wit_4_1_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) < 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  ((balance + ((Znth i values 0) - target ) ) = (PrefixImbalance (values) ((i + 1 ))))
.

Definition solver_entail_wit_4_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) >= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
|--
  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (values)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (Pre values ) ”
  &&  “ (sum_2 = (ListLib.sum (values))) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (1000000000 * n )) ”
  &&  “ (target = ((ListLib.sum (values)) ÷ n )) ”
  &&  “ (0 <= target) ”
  &&  “ (target <= 1000000000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ ((balance + ((Znth i values 0) - target ) ) = (PrefixImbalance (values) ((i + 1 )))) ”
  &&  “ (((-1000000000) * (i + 1 ) ) <= (balance + ((Znth i values 0) - target ) )) ”
  &&  “ ((balance + ((Znth i values 0) - target ) ) <= (1000000000 * (i + 1 ) )) ”
  &&  “ ((answer + (balance + ((Znth i values 0) - target ) ) ) = (PrefixTransportCost (values) ((i + 1 )))) ”
  &&  “ (0 <= (answer + (balance + ((Znth i values 0) - target ) ) )) ”
  &&  “ ((answer + (balance + ((Znth i values 0) - target ) ) ) <= ((1000000000 * (i + 1 ) ) * (i + 1 ) )) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) >= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  TT && emp 
|--
  “ ((answer + (balance + ((Znth i values 0) - target ) ) ) <= ((1000000000 * (i + 1 ) ) * (i + 1 ) )) ”
  &&  “ ((answer + (balance + ((Znth i values 0) - target ) ) ) = (PrefixTransportCost (values) ((i + 1 )))) ”
  &&  “ ((balance + ((Znth i values 0) - target ) ) = (PrefixImbalance (values) ((i + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) >= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  ((answer + (balance + ((Znth i values 0) - target ) ) ) <= ((1000000000 * (i + 1 ) ) * (i + 1 ) ))
.

Definition solver_entail_wit_4_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) >= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  ((answer + (balance + ((Znth i values 0) - target ) ) ) = (PrefixTransportCost (values) ((i + 1 ))))
.

Definition solver_entail_wit_4_2_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((balance + ((Znth i values 0) - target ) ) >= 0)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Z) (values)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH7 : (Pre values )) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : (0 <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n ))) (PreH11 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH12 : (0 <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : (0 <= i)) (PreH15 : (i <= (n - 1 ))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i ) <= balance)) (PreH18 : (balance <= (1000000000 * i ))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : (0 <= answer)) (PreH21 : (answer <= ((1000000000 * i ) * i ))),
  ((balance + ((Znth i values 0) - target ) ) = (PrefixImbalance (values) ((i + 1 ))))
.

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : (0 <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n ))) (PreH10 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH11 : (0 <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i ) <= balance)) (PreH17 : (balance <= (1000000000 * i ))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
|--
  “ (Spec values answer ) ”
  &&  (Int64Array.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : (0 <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n ))) (PreH10 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH11 : (0 <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i ) <= balance)) (PreH17 : (balance <= (1000000000 * i ))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((1000000000 * i ) * i ))),
  TT && emp 
|--
  “ (Spec values answer ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : (0 <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n ))) (PreH10 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH11 : (0 <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i ) <= balance)) (PreH17 : (balance <= (1000000000 * i ))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((1000000000 * i ) * i ))),
  (Spec values answer )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (i: Z) (sum_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values)))))) (PreH10 : (0 <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i ))),
  (Int64Array.full a n values )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (values)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (Pre values ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (sum_2 = (ListLib.sum (((@sublist Z) (0) (i) (values))))) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (1000000000 * i )) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (sum_2: Z) (target: Z) (i: Z) (balance: Z) (answer: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Z) (values)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000)))) (PreH6 : (Pre values )) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : (0 <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n ))) (PreH10 : (target = ((ListLib.sum (values)) ÷ n ))) (PreH11 : (0 <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : (0 <= i)) (PreH14 : (i <= (n - 1 ))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i ) <= balance)) (PreH17 : (balance <= (1000000000 * i ))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= ((1000000000 * i ) * i ))),
  (Int64Array.full a n values )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (((@Zlength Z) (values)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((0 <= (Znth k values 0)) /\ ((Znth k values 0) <= 1000000000))) ”
  &&  “ (Pre values ) ”
  &&  “ (sum_2 = (ListLib.sum (values))) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (1000000000 * n )) ”
  &&  “ (target = ((ListLib.sum (values)) ÷ n )) ”
  &&  “ (0 <= target) ”
  &&  “ (target <= 1000000000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (balance = (PrefixImbalance (values) (i))) ”
  &&  “ (((-1000000000) * i ) <= balance) ”
  &&  “ (balance <= (1000000000 * i )) ”
  &&  “ (answer = (PrefixTransportCost (values) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= ((1000000000 * i ) * i )) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
