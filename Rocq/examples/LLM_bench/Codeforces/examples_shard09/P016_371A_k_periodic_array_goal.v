From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P016_371A_k_periodic_array_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), (_ as k))) =>
  (“ (Pre k values ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i values 0) = 1) \/ ((Znth i values 0) = 2))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )))
  (fun '((_ as a), ((_ as n), (_ as k))) retval =>
  (“ (Spec k values retval ) ”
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
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z)  (PreH1 : (Pre k values )) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i values 0) = 1) \/ ((Znth i values 0) = 2)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  ((( &( "changes" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z)  (PreH1 : (Pre k values )) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i values 0) = 1) \/ ((Znth i values 0) = 2)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "changes" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (r: Z) (changes: Z)  (PreH1 : (r < k)) (PreH2 : (Pre k values )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH8 : (0 <= r)) (PreH9 : (r <= k)) (PreH10 : (0 <= changes)) (PreH11 : (changes <= n)) (PreH12 : (PrefixCost k r values changes )),
  ((( &( "twos" ) )) # Int  |->_)
  **  ((( &( "ones" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (r: Z) (changes: Z)  (PreH1 : (r < k)) (PreH2 : (Pre k values )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH8 : (0 <= r)) (PreH9 : (r <= k)) (PreH10 : (0 <= changes)) (PreH11 : (changes <= n)) (PreH12 : (PrefixCost k r values changes )),
  ((( &( "ones" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (IntArray.full a n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (i < n)) (PreH2 : (Pre k values )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH8 : (0 <= r)) (PreH9 : (r < k)) (PreH10 : (0 <= changes)) (PreH11 : (changes <= n)) (PreH12 : (PrefixCost k r values changes )) (PreH13 : (0 <= q)) (PreH14 : (i = (r + (q * k ) ))) (PreH15 : (r <= i)) (PreH16 : (i <= (n + r ))) (PreH17 : (0 <= ones)) (PreH18 : (0 <= twos)) (PreH19 : ((ones + twos ) <= n)) (PreH20 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ones" ) )) # Int  |-> ones)
  **  ((( &( "twos" ) )) # Int  |-> twos)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ones" ) )) # Int  |-> ones)
  **  ((( &( "twos" ) )) # Int  |-> twos)
|--
  “ ((ones + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ones + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ones" ) )) # Int  |-> ones)
  **  ((( &( "twos" ) )) # Int  |-> twos)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ones" ) )) # Int  |-> ones)
  **  ((( &( "twos" ) )) # Int  |-> twos)
|--
  “ ((twos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (twos + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ones" ) )) # Int  |-> ones)
  **  ((( &( "twos" ) )) # Int  |-> twos)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ones" ) )) # Int  |-> (ones + 1 ))
  **  ((( &( "twos" ) )) # Int  |-> twos)
|--
  “ ((i + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + k )) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ones" ) )) # Int  |-> ones)
  **  ((( &( "twos" ) )) # Int  |-> (twos + 1 ))
|--
  “ ((i + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + k )) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones >= twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "ones" ) )) # Int  |-> ones)
  **  ((( &( "twos" ) )) # Int  |-> twos)
  **  (IntArray.full a n values )
|--
  “ ((changes + twos ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (changes + twos )) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones < twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "ones" ) )) # Int  |-> ones)
  **  ((( &( "twos" ) )) # Int  |-> twos)
  **  (IntArray.full a n values )
|--
  “ ((changes + ones ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (changes + ones )) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones < twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> (changes + ones ))
  **  (IntArray.full a n values )
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones < twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> (changes + ones ))
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones >= twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> (changes + twos ))
  **  (IntArray.full a n values )
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones >= twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "changes" ) )) # Int  |-> (changes + twos ))
  **  (IntArray.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z)  (PreH1 : (Pre k values )) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i values 0) = 1) \/ ((Znth i values 0) = 2)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  (IntArray.full a n values )
|--
  “ (Pre k values ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (PrefixCost k 0 values 0 ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z)  (PreH1 : (Pre k values )) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i values 0) = 1) \/ ((Znth i values 0) = 2)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  TT && emp 
|--
  “ (PrefixCost k 0 values 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z)  (PreH1 : (Pre k values )) (PreH2 : (1 <= k)) (PreH3 : (k <= n)) (PreH4 : (n <= 100)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i values 0) = 1) \/ ((Znth i values 0) = 2)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  (PrefixCost k 0 values 0 )
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (r: Z) (changes: Z)  (PreH1 : (r < k)) (PreH2 : (Pre k values )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH8 : (0 <= r)) (PreH9 : (r <= k)) (PreH10 : (0 <= changes)) (PreH11 : (changes <= n)) (PreH12 : (PrefixCost k r values changes )),
  (IntArray.full a n values )
|--
  EX (q: Z) ,
  “ (Pre k values ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2))) ”
  &&  “ (0 <= r) ”
  &&  “ (r < k) ”
  &&  “ (0 <= changes) ”
  &&  “ (changes <= n) ”
  &&  “ (PrefixCost k r values changes ) ”
  &&  “ (0 <= q) ”
  &&  “ (r = (r + (q * k ) )) ”
  &&  “ (r <= r) ”
  &&  “ (r <= (n + r )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + 0 ) <= n) ”
  &&  “ (ResidueScan k r r values 0 0 ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (r: Z) (changes: Z)  (PreH1 : (r < k)) (PreH2 : (Pre k values )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH8 : (0 <= r)) (PreH9 : (r <= k)) (PreH10 : (0 <= changes)) (PreH11 : (changes <= n)) (PreH12 : (PrefixCost k r values changes )),
  TT && emp 
|--
  EX (q: Z) ,
  “ (0 <= q) ”
  &&  “ (r = (r + (q * k ) )) ”
  &&  “ (r <= r) ”
  &&  “ (r <= (((@Zlength Z) (values)) + r )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ ((0 + 0 ) <= ((@Zlength Z) (values))) ”
  &&  “ (ResidueScan k r r values 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_3_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
|--
  EX (q_2: Z) ,
  “ (Pre k values ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2))) ”
  &&  “ (0 <= r) ”
  &&  “ (r < k) ”
  &&  “ (0 <= changes) ”
  &&  “ (changes <= n) ”
  &&  “ (PrefixCost k r values changes ) ”
  &&  “ (0 <= q_2) ”
  &&  “ ((i + k ) = (r + (q_2 * k ) )) ”
  &&  “ (r <= (i + k )) ”
  &&  “ ((i + k ) <= (n + r )) ”
  &&  “ (0 <= (ones + 1 )) ”
  &&  “ (0 <= twos) ”
  &&  “ (((ones + 1 ) + twos ) <= n) ”
  &&  “ (ResidueScan k r (i + k ) values (ones + 1 ) twos ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) = 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  TT && emp 
|--
  EX (q_2: Z) ,
  “ (0 <= q_2) ”
  &&  “ (((r + (q * k ) ) + k ) = (r + (q_2 * k ) )) ”
  &&  “ (r <= ((r + (q * k ) ) + k )) ”
  &&  “ (((r + (q * k ) ) + k ) <= (((@Zlength Z) (values)) + r )) ”
  &&  “ (0 <= (ones + 1 )) ”
  &&  “ (((ones + 1 ) + twos ) <= ((@Zlength Z) (values))) ”
  &&  “ (ResidueScan k r ((r + (q * k ) ) + k ) values (ones + 1 ) twos ) ”
  &&  emp
).

Definition solver_entail_wit_3_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
|--
  EX (q_2: Z) ,
  “ (Pre k values ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2))) ”
  &&  “ (0 <= r) ”
  &&  “ (r < k) ”
  &&  “ (0 <= changes) ”
  &&  “ (changes <= n) ”
  &&  “ (PrefixCost k r values changes ) ”
  &&  “ (0 <= q_2) ”
  &&  “ ((i + k ) = (r + (q_2 * k ) )) ”
  &&  “ (r <= (i + k )) ”
  &&  “ ((i + k ) <= (n + r )) ”
  &&  “ (0 <= ones) ”
  &&  “ (0 <= (twos + 1 )) ”
  &&  “ ((ones + (twos + 1 ) ) <= n) ”
  &&  “ (ResidueScan k r (i + k ) values ones (twos + 1 ) ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : ((Znth i values 0) <> 1)) (PreH2 : (i < n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  TT && emp 
|--
  EX (q_2: Z) ,
  “ (0 <= q_2) ”
  &&  “ (((r + (q * k ) ) + k ) = (r + (q_2 * k ) )) ”
  &&  “ (r <= ((r + (q * k ) ) + k )) ”
  &&  “ (((r + (q * k ) ) + k ) <= (((@Zlength Z) (values)) + r )) ”
  &&  “ (0 <= (twos + 1 )) ”
  &&  “ ((ones + (twos + 1 ) ) <= ((@Zlength Z) (values))) ”
  &&  “ (ResidueScan k r ((r + (q * k ) ) + k ) values ones (twos + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_4_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones < twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
|--
  “ (Pre k values ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2))) ”
  &&  “ (0 <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= k) ”
  &&  “ (0 <= (changes + ones )) ”
  &&  “ ((changes + ones ) <= n) ”
  &&  “ (PrefixCost k (r + 1 ) values (changes + ones ) ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones < twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  TT && emp 
|--
  “ (PrefixCost k (r + 1 ) values (changes + ones ) ) ”
  &&  “ ((changes + ones ) <= n) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones < twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (PrefixCost k (r + 1 ) values (changes + ones ) )
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones < twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  ((changes + ones ) <= n)
.

Definition solver_entail_wit_4_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones >= twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
|--
  “ (Pre k values ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2))) ”
  &&  “ (0 <= (r + 1 )) ”
  &&  “ ((r + 1 ) <= k) ”
  &&  “ (0 <= (changes + twos )) ”
  &&  “ ((changes + twos ) <= n) ”
  &&  “ (PrefixCost k (r + 1 ) values (changes + twos ) ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones >= twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  TT && emp 
|--
  “ (PrefixCost k (r + 1 ) values (changes + twos ) ) ”
  &&  “ ((changes + twos ) <= n) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones >= twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  (PrefixCost k (r + 1 ) values (changes + twos ) )
.

Definition solver_entail_wit_4_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (ones >= twos)) (PreH2 : (i >= n)) (PreH3 : (Pre k values )) (PreH4 : (1 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH9 : (0 <= r)) (PreH10 : (r < k)) (PreH11 : (0 <= changes)) (PreH12 : (changes <= n)) (PreH13 : (PrefixCost k r values changes )) (PreH14 : (0 <= q)) (PreH15 : (i = (r + (q * k ) ))) (PreH16 : (r <= i)) (PreH17 : (i <= (n + r ))) (PreH18 : (0 <= ones)) (PreH19 : (0 <= twos)) (PreH20 : ((ones + twos ) <= n)) (PreH21 : (ResidueScan k r i values ones twos )),
  ((changes + twos ) <= n)
.

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (r: Z) (changes: Z)  (PreH1 : (r >= k)) (PreH2 : (Pre k values )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH8 : (0 <= r)) (PreH9 : (r <= k)) (PreH10 : (0 <= changes)) (PreH11 : (changes <= n)) (PreH12 : (PrefixCost k r values changes )),
  (IntArray.full a n values )
|--
  “ (Spec k values changes ) ”
  &&  (IntArray.full a n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (r: Z) (changes: Z)  (PreH1 : (r >= k)) (PreH2 : (Pre k values )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH8 : (0 <= r)) (PreH9 : (r <= k)) (PreH10 : (0 <= changes)) (PreH11 : (changes <= n)) (PreH12 : (PrefixCost k r values changes )),
  TT && emp 
|--
  “ (Spec k values changes ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (r: Z) (changes: Z)  (PreH1 : (r >= k)) (PreH2 : (Pre k values )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH8 : (0 <= r)) (PreH9 : (r <= k)) (PreH10 : (0 <= changes)) (PreH11 : (changes <= n)) (PreH12 : (PrefixCost k r values changes )),
  (Spec k values changes )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (q: Z) (r: Z) (changes: Z) (i: Z) (ones: Z) (twos: Z)  (PreH1 : (i < n)) (PreH2 : (Pre k values )) (PreH3 : (1 <= k)) (PreH4 : (k <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2)))) (PreH8 : (0 <= r)) (PreH9 : (r < k)) (PreH10 : (0 <= changes)) (PreH11 : (changes <= n)) (PreH12 : (PrefixCost k r values changes )) (PreH13 : (0 <= q)) (PreH14 : (i = (r + (q * k ) ))) (PreH15 : (r <= i)) (PreH16 : (i <= (n + r ))) (PreH17 : (0 <= ones)) (PreH18 : (0 <= twos)) (PreH19 : ((ones + twos ) <= n)) (PreH20 : (ResidueScan k r i values ones twos )),
  (IntArray.full a n values )
|--
  “ (i < n) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j values 0) = 1) \/ ((Znth j values 0) = 2))) ”
  &&  “ (0 <= r) ”
  &&  “ (r < k) ”
  &&  “ (0 <= changes) ”
  &&  “ (changes <= n) ”
  &&  “ (PrefixCost k r values changes ) ”
  &&  “ (0 <= q) ”
  &&  “ (i = (r + (q * k ) )) ”
  &&  “ (r <= i) ”
  &&  “ (i <= (n + r )) ”
  &&  “ (0 <= ones) ”
  &&  “ (0 <= twos) ”
  &&  “ ((ones + twos ) <= n) ”
  &&  “ (ResidueScan k r i values ones twos ) ”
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
