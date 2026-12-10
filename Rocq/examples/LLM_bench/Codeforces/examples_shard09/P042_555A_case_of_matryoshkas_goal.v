From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P042_555A_case_of_matryoshkas_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32;  * i32; i32; i32], i64)%ctype :=
  fun F =>
ALL (chains: (@list (@list Z))),
HoareFun ([i32;  * i32; i32; i32], i64)%ctype
  (fun '((_ as n), ((_ as m), ((_ as k), (_ as p)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n))) ”
  &&  “ (Pre n chains ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n))) ”
  &&  “ (k = ((@Zlength (@list Z)) (chains))) ”
  &&  “ (p = (usable_prefix (chains))) ”
  &&  (IntArray.full m k (ChainLengths (chains)) )))
  (fun '((_ as n), ((_ as m), ((_ as k), (_ as p)))) retval =>
  (“ (Spec n chains retval ) ”
  &&  (IntArray.full m k (ChainLengths (chains)) )))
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
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n)))) (PreH6 : (Pre n chains )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n)))) (PreH8 : (k = ((@Zlength (@list Z)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))),
  ((( &( "ops" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n)))) (PreH6 : (Pre n chains )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n)))) (PreH8 : (k = ((@Zlength (@list Z)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ops" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  (IntArray.full m k (ChainLengths (chains)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ops" ) )) # Int64  |-> (ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  (IntArray.full m k (ChainLengths (chains)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ops" ) )) # Int64  |-> (ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  (IntArray.full m k (ChainLengths (chains)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ops" ) )) # Int64  |-> ops)
|--
  “ ((ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) )) ”
.

Definition solver_safety_wit_6 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  (IntArray.full m k (ChainLengths (chains)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ops" ) )) # Int64  |-> ops)
|--
  “ (((Znth i (ChainLengths (chains)) 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (ChainLengths (chains)) 0) - 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  (IntArray.full m k (ChainLengths (chains)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ops" ) )) # Int64  |-> ops)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ops" ) )) # Int64  |-> ops)
  **  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ ((ops - (p - 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ops - (p - 1 ) )) ”
.

Definition solver_safety_wit_9 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ops" ) )) # Int64  |-> ops)
  **  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ ((p - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p - 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ops" ) )) # Int64  |-> ops)
  **  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ops" ) )) # Int64  |-> (ops - (p - 1 ) ))
  **  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ (((ops - (p - 1 ) ) + (n - p ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((ops - (p - 1 ) ) + (n - p ) )) ”
.

Definition solver_safety_wit_12 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Ptr  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ops" ) )) # Int64  |-> (ops - (p - 1 ) ))
  **  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ ((n - p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - p )) ”
.

Definition solver_entail_wit_1 :=
(
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n)))) (PreH6 : (Pre n chains )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n)))) (PreH8 : (k = ((@Zlength (@list Z)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))),
  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (Pre n chains ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n))) ”
  &&  “ (k = ((@Zlength (@list Z)) (chains))) ”
  &&  “ (p = (usable_prefix (chains))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = (PrefixExtractionCost (chains) (0))) ”
  &&  (IntArray.full m k (ChainLengths (chains)) )
) \/
(
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n)))) (PreH6 : (Pre n chains )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n)))) (PreH8 : (k = ((@Zlength (@list Z)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))),
  TT && emp 
|--
  “ (0 = (PrefixExtractionCost (chains) (0))) ”
  &&  “ (p <= n) ”
  &&  “ (1 <= p) ”
  &&  “ (k <= n) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n)))) (PreH6 : (Pre n chains )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n)))) (PreH8 : (k = ((@Zlength (@list Z)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))),
  (0 = (PrefixExtractionCost (chains) (0)))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n)))) (PreH6 : (Pre n chains )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n)))) (PreH8 : (k = ((@Zlength (@list Z)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))),
  (p <= n)
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n)))) (PreH6 : (Pre n chains )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n)))) (PreH8 : (k = ((@Zlength (@list Z)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))),
  (1 <= p)
.

Definition solver_entail_wit_1_split_goal_4 :=
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((1 <= (Znth i (ChainLengths (chains)) 0)) /\ ((Znth i (ChainLengths (chains)) 0) <= n)))) (PreH6 : (Pre n chains )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i (concat (chains)) 0)) /\ ((Znth i (concat (chains)) 0) <= n)))) (PreH8 : (k = ((@Zlength (@list Z)) (chains)))) (PreH9 : (p = (usable_prefix (chains)))),
  (k <= n)
.

Definition solver_entail_wit_2 :=
(
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (Pre n chains ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n))) ”
  &&  “ (k = ((@Zlength (@list Z)) (chains))) ”
  &&  “ (p = (usable_prefix (chains))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= k) ”
  &&  “ (0 <= (ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) )) ”
  &&  “ ((ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) ) <= n) ”
  &&  “ ((ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) ) = (PrefixExtractionCost (chains) ((i + 1 )))) ”
  &&  (IntArray.full m k (ChainLengths (chains)) )
) \/
(
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  TT && emp 
|--
  “ ((ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) ) = (PrefixExtractionCost (chains) ((i + 1 )))) ”
  &&  “ ((ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) ) <= n) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  ((ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) ) = (PrefixExtractionCost (chains) ((i + 1 ))))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  ((ops + ((Znth i (ChainLengths (chains)) 0) - 1 ) ) <= n)
.

Definition solver_entail_wit_3 :=
(
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ (Spec n chains ((ops - (p - 1 ) ) + (n - p ) ) ) ”
  &&  (IntArray.full m k (ChainLengths (chains)) )
) \/
(
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  TT && emp 
|--
  “ (Spec n chains ((ops - (p - 1 ) ) + (n - p ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (chains: (@list (@list Z))) (n: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  (Spec n chains ((ops - (p - 1 ) ) + (n - p ) ) )
.

Definition solver_return_wit_1 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (ops: Z)  (PreH1 : (Spec n chains ops )),
  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ (Spec n chains ops ) ”
  &&  (IntArray.full m k (ChainLengths (chains)) )
.

Definition solver_partial_solve_wit_1 :=
forall (chains: (@list (@list Z))) (n: Z) (m: Z) (k: Z) (p: Z) (i: Z) (ops: Z)  (PreH1 : (i < k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (Pre n chains )) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n)))) (PreH6 : (k = ((@Zlength (@list Z)) (chains)))) (PreH7 : (p = (usable_prefix (chains)))) (PreH8 : (1 <= k)) (PreH9 : (k <= n)) (PreH10 : (1 <= p)) (PreH11 : (p <= n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n)))) (PreH13 : (0 <= i)) (PreH14 : (i <= k)) (PreH15 : (0 <= ops)) (PreH16 : (ops <= n)) (PreH17 : (ops = (PrefixExtractionCost (chains) (i)))),
  (IntArray.full m k (ChainLengths (chains)) )
|--
  “ (i < k) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (Pre n chains ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j (concat (chains)) 0)) /\ ((Znth j (concat (chains)) 0) <= n))) ”
  &&  “ (k = ((@Zlength (@list Z)) (chains))) ”
  &&  “ (p = (usable_prefix (chains))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < k)) -> ((1 <= (Znth j (ChainLengths (chains)) 0)) /\ ((Znth j (ChainLengths (chains)) 0) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (0 <= ops) ”
  &&  “ (ops <= n) ”
  &&  “ (ops = (PrefixExtractionCost (chains) (i))) ”
  &&  (((m + (i * sizeof(INT)))) # Int  |-> (Znth i (ChainLengths (chains)) 0))
  **  (IntArray.missing_i m i 0 k (ChainLengths (chains)) )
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
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
