From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32], i64)%ctype :=
  fun F =>
ALL (bits: (@list Z)),
HoareFun ([ * i8; i32], i64)%ctype
  (fun '((_ as s), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i bits 0) = 48) \/ ((Znth i bits 0) = 49))) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  (CharArray.full s n bits )))
  (fun '((_ as s), (_ as n)) retval =>
  (“ (Spec bits retval ) ”
  &&  (CharArray.full s n bits )))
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
forall (bits: (@list Z)) (s: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i bits 0) = 48) \/ ((Znth i bits 0) = 49)))) (PreH4 : (n = ((@Zlength Z) (bits)))),
  ((( &( "total" ) )) # Int64  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s n bits )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (bits: (@list Z)) (s: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i bits 0) = 48) \/ ((Znth i bits 0) = 49)))) (PreH4 : (n = ((@Zlength Z) (bits)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int64  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s n bits )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= ((i * n ) * n ))) (PreH10 : (CompletedRows bits i total )),
  ((( &( "cover" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (CharArray.full s n bits )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= ((i * n ) * n ))) (PreH10 : (CompletedRows bits i total )),
  ((( &( "cover" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (CharArray.full s n bits )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= ((i * n ) * n ))) (PreH10 : (CompletedRows bits i total )),
  ((( &( "cnt" ) )) # Int64  |->_)
  **  ((( &( "cover" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (CharArray.full s n bits )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1 ) <= cover)) (PreH11 : (cover <= (k + 1 ))) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= (k - i ))) (PreH14 : (0 <= base)) (PreH15 : (base <= ((i * n ) * n ))) (PreH16 : (0 <= row_total)) (PreH17 : (row_total <= ((k - i ) * n ))) (PreH18 : (total = (base + row_total ))) (PreH19 : (CompletedRows bits i base )) (PreH20 : (CurrentRow bits i k row_total )) (PreH21 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_7 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k > cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((cnt + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (cnt + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k > cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k > cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "cnt" ) )) # Int64  |-> (cnt + 1 ))
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((k + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 2 )) ”
.

Definition solver_safety_wit_10 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k > cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "cnt" ) )) # Int64  |-> (cnt + 1 ))
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_11 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "cnt" ) )) # Int64  |-> (cnt + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cover" ) )) # Int  |-> (k + 2 ))
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((total + (cnt + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (cnt + 1 ) )) ”
.

Definition solver_safety_wit_12 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((total + cnt ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + cnt )) ”
.

Definition solver_safety_wit_13 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((total + cnt ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + cnt )) ”
.

Definition solver_safety_wit_14 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "cnt" ) )) # Int64  |-> (cnt + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cover" ) )) # Int  |-> (k + 2 ))
  **  ((( &( "total" ) )) # Int64  |-> (total + (cnt + 1 ) ))
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "cnt" ) )) # Int64  |-> (cnt + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cover" ) )) # Int  |-> (k + 2 ))
  **  ((( &( "total" ) )) # Int64  |-> (total + (cnt + 1 ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "total" ) )) # Int64  |-> (total + cnt ))
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "total" ) )) # Int64  |-> (total + cnt ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "total" ) )) # Int64  |-> (total + cnt ))
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s n bits )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "total" ) )) # Int64  |-> (total + cnt ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1 ) <= cover)) (PreH11 : (cover <= (k + 1 ))) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= (k - i ))) (PreH14 : (0 <= base)) (PreH15 : (base <= ((i * n ) * n ))) (PreH16 : (0 <= row_total)) (PreH17 : (row_total <= ((k - i ) * n ))) (PreH18 : (total = (base + row_total ))) (PreH19 : (CompletedRows bits i base )) (PreH20 : (CurrentRow bits i k row_total )) (PreH21 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (CharArray.full s n bits )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1 ) <= cover)) (PreH11 : (cover <= (k + 1 ))) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= (k - i ))) (PreH14 : (0 <= base)) (PreH15 : (base <= ((i * n ) * n ))) (PreH16 : (0 <= row_total)) (PreH17 : (row_total <= ((k - i ) * n ))) (PreH18 : (total = (base + row_total ))) (PreH19 : (CompletedRows bits i base )) (PreH20 : (CurrentRow bits i k row_total )) (PreH21 : (PrefixCoverSummary bits i k cover cnt )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (CharArray.full s n bits )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i bits 0) = 48) \/ ((Znth i bits 0) = 49)))) (PreH4 : (n = ((@Zlength Z) (bits)))),
  (CharArray.full s n bits )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((0 * n ) * n )) ”
  &&  “ (CompletedRows bits 0 0 ) ”
  &&  (CharArray.full s n bits )
) \/
(
forall (bits: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i bits 0) = 48) \/ ((Znth i bits 0) = 49)))) (PreH4 : (n = ((@Zlength Z) (bits)))),
  TT && emp 
|--
  “ (CompletedRows bits 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (bits: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i bits 0) = 48) \/ ((Znth i bits 0) = 49)))) (PreH4 : (n = ((@Zlength Z) (bits)))),
  (CompletedRows bits 0 0 )
.

Definition solver_entail_wit_2 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= ((i * n ) * n ))) (PreH10 : (CompletedRows bits i total )),
  (CharArray.full s n bits )
|--
  EX (base: Z)  (row_total: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= i) ”
  &&  “ (i <= n) ”
  &&  “ ((i - 1 ) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (i + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (i - i )) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= ((i * n ) * n )) ”
  &&  “ (0 <= row_total) ”
  &&  “ (row_total <= ((i - i ) * n )) ”
  &&  “ (total = (base + row_total )) ”
  &&  “ (CompletedRows bits i base ) ”
  &&  “ (CurrentRow bits i i row_total ) ”
  &&  “ (PrefixCoverSummary bits i i (i - 1 ) 0 ) ”
  &&  (CharArray.full s n bits )
) \/
(
forall (bits: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= ((i * n ) * n ))) (PreH10 : (CompletedRows bits i total )),
  TT && emp 
|--
  EX (base: Z)  (row_total: Z) ,
  “ (i <= i) ”
  &&  “ ((i - 1 ) <= (i - 1 )) ”
  &&  “ ((i - 1 ) <= (i + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (i - i )) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= ((i * ((@Zlength Z) (bits)) ) * ((@Zlength Z) (bits)) )) ”
  &&  “ (0 <= row_total) ”
  &&  “ (row_total <= ((i - i ) * ((@Zlength Z) (bits)) )) ”
  &&  “ (total = (base + row_total )) ”
  &&  “ (CompletedRows bits i base ) ”
  &&  “ (CurrentRow bits i i row_total ) ”
  &&  “ (PrefixCoverSummary bits i i (i - 1 ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_3_1 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k > cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
|--
  “ (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) ) ”
  &&  “ (k > cover) ”
  &&  “ ((Znth k bits 0) = 49) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= k) ”
  &&  “ (k <= n) ”
  &&  “ ((i - 1 ) <= cover) ”
  &&  “ (cover <= (k + 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= (k - i )) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= ((i * n ) * n )) ”
  &&  “ (0 <= row_total) ”
  &&  “ (row_total <= ((k - i ) * n )) ”
  &&  “ (total = (base + row_total )) ”
  &&  “ (CompletedRows bits i base ) ”
  &&  “ (CurrentRow bits i k row_total ) ”
  &&  “ (PrefixCoverSummary bits i k cover cnt ) ”
  &&  (CharArray.full s n bits )
) \/
(
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k > cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  TT && emp 
|--
  “ (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k > cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )
.

Definition solver_entail_wit_3_2 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : ((Znth k bits 0) <> 49)) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (n = ((@Zlength Z) (bits)))) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i <= k)) (PreH10 : (k <= n)) (PreH11 : ((i - 1 ) <= cover)) (PreH12 : (cover <= (k + 1 ))) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= (k - i ))) (PreH15 : (0 <= base)) (PreH16 : (base <= ((i * n ) * n ))) (PreH17 : (0 <= row_total)) (PreH18 : (row_total <= ((k - i ) * n ))) (PreH19 : (total = (base + row_total ))) (PreH20 : (CompletedRows bits i base )) (PreH21 : (CurrentRow bits i k row_total )) (PreH22 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "cnt" ) )) # Int64  |-> cnt)
|--
  “ (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt ) ”
  &&  “ ((Znth k bits 0) <> 49) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= k) ”
  &&  “ (k <= n) ”
  &&  “ ((i - 1 ) <= cover) ”
  &&  “ (cover <= (k + 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= (k - i )) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= ((i * n ) * n )) ”
  &&  “ (0 <= row_total) ”
  &&  “ (row_total <= ((k - i ) * n )) ”
  &&  “ (total = (base + row_total )) ”
  &&  “ (CompletedRows bits i base ) ”
  &&  “ (CurrentRow bits i k row_total ) ”
  &&  “ (PrefixCoverSummary bits i k cover cnt ) ”
  &&  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  (CharArray.full s n bits )
  **  ((( &( "cover" ) )) # Int  |-> cover)
) \/
(
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : ((Znth k bits 0) <> 49)) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (n = ((@Zlength Z) (bits)))) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i <= k)) (PreH10 : (k <= n)) (PreH11 : ((i - 1 ) <= cover)) (PreH12 : (cover <= (k + 1 ))) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= (k - i ))) (PreH15 : (0 <= base)) (PreH16 : (base <= ((i * n ) * n ))) (PreH17 : (0 <= row_total)) (PreH18 : (row_total <= ((k - i ) * n ))) (PreH19 : (total = (base + row_total ))) (PreH20 : (CompletedRows bits i base )) (PreH21 : (CurrentRow bits i k row_total )) (PreH22 : (PrefixCoverSummary bits i k cover cnt )),
  TT && emp 
|--
  “ (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt ) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : ((Znth k bits 0) <> 49)) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (n = ((@Zlength Z) (bits)))) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (i <= k)) (PreH10 : (k <= n)) (PreH11 : ((i - 1 ) <= cover)) (PreH12 : (cover <= (k + 1 ))) (PreH13 : (0 <= cnt)) (PreH14 : (cnt <= (k - i ))) (PreH15 : (0 <= base)) (PreH16 : (base <= ((i * n ) * n ))) (PreH17 : (0 <= row_total)) (PreH18 : (row_total <= ((k - i ) * n ))) (PreH19 : (total = (base + row_total ))) (PreH20 : (CompletedRows bits i base )) (PreH21 : (CurrentRow bits i k row_total )) (PreH22 : (PrefixCoverSummary bits i k cover cnt )),
  (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )
.

Definition solver_entail_wit_3_3 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k <= cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
  **  ((( &( "cover" ) )) # Int  |-> cover)
  **  ((( &( "cnt" ) )) # Int64  |-> cnt)
|--
  “ (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt ) ”
  &&  “ (k <= cover) ”
  &&  “ ((Znth k bits 0) = 49) ”
  &&  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= k) ”
  &&  “ (k <= n) ”
  &&  “ ((i - 1 ) <= cover) ”
  &&  “ (cover <= (k + 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= (k - i )) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= ((i * n ) * n )) ”
  &&  “ (0 <= row_total) ”
  &&  “ (row_total <= ((k - i ) * n )) ”
  &&  “ (total = (base + row_total )) ”
  &&  “ (CompletedRows bits i base ) ”
  &&  “ (CurrentRow bits i k row_total ) ”
  &&  “ (PrefixCoverSummary bits i k cover cnt ) ”
  &&  ((( &( "cnt" ) )) # Int64  |-> cnt)
  **  (CharArray.full s n bits )
  **  ((( &( "cover" ) )) # Int  |-> cover)
) \/
(
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k <= cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  TT && emp 
|--
  “ (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt ) ”
  &&  emp
).

Definition solver_entail_wit_3_3_split_goal_1 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k <= cover)) (PreH2 : ((Znth k bits 0) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )
.

Definition solver_entail_wit_4_1 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
|--
  EX (base_2: Z)  (row_total_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ ((i - 1 ) <= (k + 2 )) ”
  &&  “ ((k + 2 ) <= ((k + 1 ) + 1 )) ”
  &&  “ (0 <= (cnt + 1 )) ”
  &&  “ ((cnt + 1 ) <= ((k + 1 ) - i )) ”
  &&  “ (0 <= base_2) ”
  &&  “ (base_2 <= ((i * n ) * n )) ”
  &&  “ (0 <= row_total_2) ”
  &&  “ (row_total_2 <= (((k + 1 ) - i ) * n )) ”
  &&  “ ((total + (cnt + 1 ) ) = (base_2 + row_total_2 )) ”
  &&  “ (CompletedRows bits i base_2 ) ”
  &&  “ (CurrentRow bits i (k + 1 ) row_total_2 ) ”
  &&  “ (PrefixCoverSummary bits i (k + 1 ) (k + 2 ) (cnt + 1 ) ) ”
  &&  (CharArray.full s n bits )
) \/
(
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  TT && emp 
|--
  “ (PrefixCoverSummary bits i (k + 1 ) (k + 2 ) (cnt + 1 ) ) ”
  &&  “ (CurrentRow bits i (k + 1 ) (cnt + 1 ) ) ”
  &&  “ (CompletedRows bits i (base + row_total ) ) ”
  &&  “ ((cnt + 1 ) <= (((k + 1 ) - i ) * n )) ”
  &&  “ ((base + row_total ) <= ((i * n ) * n )) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  (PrefixCoverSummary bits i (k + 1 ) (k + 2 ) (cnt + 1 ) )
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  (CurrentRow bits i (k + 1 ) (cnt + 1 ) )
.

Definition solver_entail_wit_4_1_split_goal_3 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  (CompletedRows bits i (base + row_total ) )
.

Definition solver_entail_wit_4_1_split_goal_4 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  ((cnt + 1 ) <= (((k + 1 ) - i ) * n ))
.

Definition solver_entail_wit_4_1_split_goal_5 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) (cnt + 1 ) )) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  ((base + row_total ) <= ((i * n ) * n ))
.

Definition solver_entail_wit_4_2 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
|--
  EX (base_2: Z)  (row_total_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ ((i - 1 ) <= cover) ”
  &&  “ (cover <= ((k + 1 ) + 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= ((k + 1 ) - i )) ”
  &&  “ (0 <= base_2) ”
  &&  “ (base_2 <= ((i * n ) * n )) ”
  &&  “ (0 <= row_total_2) ”
  &&  “ (row_total_2 <= (((k + 1 ) - i ) * n )) ”
  &&  “ ((total + cnt ) = (base_2 + row_total_2 )) ”
  &&  “ (CompletedRows bits i base_2 ) ”
  &&  “ (CurrentRow bits i (k + 1 ) row_total_2 ) ”
  &&  “ (PrefixCoverSummary bits i (k + 1 ) cover cnt ) ”
  &&  (CharArray.full s n bits )
) \/
(
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  TT && emp 
|--
  “ (PrefixCoverSummary bits i (k + 1 ) cover cnt ) ”
  &&  “ (CurrentRow bits i (k + 1 ) cnt ) ”
  &&  “ (CompletedRows bits i (base + row_total ) ) ”
  &&  “ (cnt <= (((k + 1 ) - i ) * n )) ”
  &&  “ ((base + row_total ) <= ((i * n ) * n )) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (PrefixCoverSummary bits i (k + 1 ) cover cnt )
.

Definition solver_entail_wit_4_2_split_goal_2 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (CurrentRow bits i (k + 1 ) cnt )
.

Definition solver_entail_wit_4_2_split_goal_3 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (CompletedRows bits i (base + row_total ) )
.

Definition solver_entail_wit_4_2_split_goal_4 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  (cnt <= (((k + 1 ) - i ) * n ))
.

Definition solver_entail_wit_4_2_split_goal_5 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : ((Znth k bits 0) <> 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Z) (bits)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1 ) <= cover)) (PreH13 : (cover <= (k + 1 ))) (PreH14 : (0 <= cnt)) (PreH15 : (cnt <= (k - i ))) (PreH16 : (0 <= base)) (PreH17 : (base <= ((i * n ) * n ))) (PreH18 : (0 <= row_total)) (PreH19 : (row_total <= ((k - i ) * n ))) (PreH20 : (total = (base + row_total ))) (PreH21 : (CompletedRows bits i base )) (PreH22 : (CurrentRow bits i k row_total )) (PreH23 : (PrefixCoverSummary bits i k cover cnt )),
  ((base + row_total ) <= ((i * n ) * n ))
.

Definition solver_entail_wit_4_3 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
|--
  EX (base_2: Z)  (row_total_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ ((i - 1 ) <= cover) ”
  &&  “ (cover <= ((k + 1 ) + 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= ((k + 1 ) - i )) ”
  &&  “ (0 <= base_2) ”
  &&  “ (base_2 <= ((i * n ) * n )) ”
  &&  “ (0 <= row_total_2) ”
  &&  “ (row_total_2 <= (((k + 1 ) - i ) * n )) ”
  &&  “ ((total + cnt ) = (base_2 + row_total_2 )) ”
  &&  “ (CompletedRows bits i base_2 ) ”
  &&  “ (CurrentRow bits i (k + 1 ) row_total_2 ) ”
  &&  “ (PrefixCoverSummary bits i (k + 1 ) cover cnt ) ”
  &&  (CharArray.full s n bits )
) \/
(
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  TT && emp 
|--
  “ (PrefixCoverSummary bits i (k + 1 ) cover cnt ) ”
  &&  “ (CurrentRow bits i (k + 1 ) cnt ) ”
  &&  “ (CompletedRows bits i (base + row_total ) ) ”
  &&  “ (cnt <= (((k + 1 ) - i ) * n )) ”
  &&  “ ((base + row_total ) <= ((i * n ) * n )) ”
  &&  emp
).

Definition solver_entail_wit_4_3_split_goal_1 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  (PrefixCoverSummary bits i (k + 1 ) cover cnt )
.

Definition solver_entail_wit_4_3_split_goal_2 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  (CurrentRow bits i (k + 1 ) cnt )
.

Definition solver_entail_wit_4_3_split_goal_3 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  (CompletedRows bits i (base + row_total ) )
.

Definition solver_entail_wit_4_3_split_goal_4 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  (cnt <= (((k + 1 ) - i ) * n ))
.

Definition solver_entail_wit_4_3_split_goal_5 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (FValue ((@sublist Z) (i) ((k + 1 )) (bits)) cnt )) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits 0) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Z) (bits)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1 ) <= cover)) (PreH14 : (cover <= (k + 1 ))) (PreH15 : (0 <= cnt)) (PreH16 : (cnt <= (k - i ))) (PreH17 : (0 <= base)) (PreH18 : (base <= ((i * n ) * n ))) (PreH19 : (0 <= row_total)) (PreH20 : (row_total <= ((k - i ) * n ))) (PreH21 : (total = (base + row_total ))) (PreH22 : (CompletedRows bits i base )) (PreH23 : (CurrentRow bits i k row_total )) (PreH24 : (PrefixCoverSummary bits i k cover cnt )),
  ((base + row_total ) <= ((i * n ) * n ))
.

Definition solver_entail_wit_5 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1 ) <= cover)) (PreH11 : (cover <= (k + 1 ))) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= (k - i ))) (PreH14 : (0 <= base)) (PreH15 : (base <= ((i * n ) * n ))) (PreH16 : (0 <= row_total)) (PreH17 : (row_total <= ((k - i ) * n ))) (PreH18 : (total = (base + row_total ))) (PreH19 : (CompletedRows bits i base )) (PreH20 : (CurrentRow bits i k row_total )) (PreH21 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (((i + 1 ) * n ) * n )) ”
  &&  “ (CompletedRows bits (i + 1 ) total ) ”
  &&  (CharArray.full s n bits )
) \/
(
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1 ) <= cover)) (PreH11 : (cover <= (k + 1 ))) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= (k - i ))) (PreH14 : (0 <= base)) (PreH15 : (base <= ((i * n ) * n ))) (PreH16 : (0 <= row_total)) (PreH17 : (row_total <= ((k - i ) * n ))) (PreH18 : (total = (base + row_total ))) (PreH19 : (CompletedRows bits i base )) (PreH20 : (CurrentRow bits i k row_total )) (PreH21 : (PrefixCoverSummary bits i k cover cnt )),
  TT && emp 
|--
  “ (CompletedRows bits (i + 1 ) (base + row_total ) ) ”
  &&  “ ((base + row_total ) <= (((i + 1 ) * n ) * n )) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1 ) <= cover)) (PreH11 : (cover <= (k + 1 ))) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= (k - i ))) (PreH14 : (0 <= base)) (PreH15 : (base <= ((i * n ) * n ))) (PreH16 : (0 <= row_total)) (PreH17 : (row_total <= ((k - i ) * n ))) (PreH18 : (total = (base + row_total ))) (PreH19 : (CompletedRows bits i base )) (PreH20 : (CurrentRow bits i k row_total )) (PreH21 : (PrefixCoverSummary bits i k cover cnt )),
  (CompletedRows bits (i + 1 ) (base + row_total ) )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (bits: (@list Z)) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1 ) <= cover)) (PreH11 : (cover <= (k + 1 ))) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= (k - i ))) (PreH14 : (0 <= base)) (PreH15 : (base <= ((i * n ) * n ))) (PreH16 : (0 <= row_total)) (PreH17 : (row_total <= ((k - i ) * n ))) (PreH18 : (total = (base + row_total ))) (PreH19 : (CompletedRows bits i base )) (PreH20 : (CurrentRow bits i k row_total )) (PreH21 : (PrefixCoverSummary bits i k cover cnt )),
  ((base + row_total ) <= (((i + 1 ) * n ) * n ))
.

Definition solver_return_wit_1 :=
(
forall (bits: (@list Z)) (s: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= ((i * n ) * n ))) (PreH10 : (CompletedRows bits i total )),
  (CharArray.full s n bits )
|--
  “ (Spec bits total ) ”
  &&  (CharArray.full s n bits )
) \/
(
forall (bits: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= ((i * n ) * n ))) (PreH10 : (CompletedRows bits i total )),
  TT && emp 
|--
  “ (Spec bits total ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (bits: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= ((i * n ) * n ))) (PreH10 : (CompletedRows bits i total )),
  (Spec bits total )
.

Definition solver_partial_solve_wit_1 :=
forall (bits: (@list Z)) (s: Z) (n: Z) (base: Z) (row_total: Z) (i: Z) (k: Z) (cover: Z) (cnt: Z) (total: Z)  (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Z) (bits)))) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1 ) <= cover)) (PreH11 : (cover <= (k + 1 ))) (PreH12 : (0 <= cnt)) (PreH13 : (cnt <= (k - i ))) (PreH14 : (0 <= base)) (PreH15 : (base <= ((i * n ) * n ))) (PreH16 : (0 <= row_total)) (PreH17 : (row_total <= ((k - i ) * n ))) (PreH18 : (total = (base + row_total ))) (PreH19 : (CompletedRows bits i base )) (PreH20 : (CurrentRow bits i k row_total )) (PreH21 : (PrefixCoverSummary bits i k cover cnt )),
  (CharArray.full s n bits )
|--
  “ (k < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (n = ((@Zlength Z) (bits))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j bits 0) = 48) \/ ((Znth j bits 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= k) ”
  &&  “ (k <= n) ”
  &&  “ ((i - 1 ) <= cover) ”
  &&  “ (cover <= (k + 1 )) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= (k - i )) ”
  &&  “ (0 <= base) ”
  &&  “ (base <= ((i * n ) * n )) ”
  &&  “ (0 <= row_total) ”
  &&  “ (row_total <= ((k - i ) * n )) ”
  &&  “ (total = (base + row_total )) ”
  &&  “ (CompletedRows bits i base ) ”
  &&  “ (CurrentRow bits i k row_total ) ”
  &&  “ (PrefixCoverSummary bits i k cover cnt ) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char  |-> (Znth k bits 0))
  **  (CharArray.missing_i s k 0 n bits )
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
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
