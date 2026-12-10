From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P001_1031A_golden_plate_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i64)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i64)%ctype
  (fun '((_ as w), ((_ as h), (_ as k))) =>
  (“ (3 <= w) ”
  &&  “ (w <= 100) ”
  &&  “ (3 <= h) ”
  &&  “ (h <= 100) ”
  &&  “ (1 <= k) ”
  &&  “ ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 )) ”
  &&  emp))
  (fun '((_ as w), ((_ as h), (_ as k))) retval =>
  (“ (Spec w h k retval ) ”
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
forall (w: Z) (h: Z) (k: Z)  (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))),
  ((( &( "total" ) )) # Int64  |->_)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (w: Z) (h: Z) (k: Z)  (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int64  |-> 0)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "H" ) )) # Int64  |->_)
  **  ((( &( "W" ) )) # Int64  |-> (w - (4 * i ) ))
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((h - (4 * i ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (h - (4 * i ) )) ”
.

Definition solver_safety_wit_4 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "H" ) )) # Int64  |->_)
  **  ((( &( "W" ) )) # Int64  |-> (w - (4 * i ) ))
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((4 * i ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (4 * i )) ”
.

Definition solver_safety_wit_5 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "H" ) )) # Int64  |->_)
  **  ((( &( "W" ) )) # Int64  |-> (w - (4 * i ) ))
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (4 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 4) ”
.

Definition solver_safety_wit_6 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "W" ) )) # Int64  |->_)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((w - (4 * i ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (w - (4 * i ) )) ”
.

Definition solver_safety_wit_7 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "W" ) )) # Int64  |->_)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((4 * i ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (4 * i )) ”
.

Definition solver_safety_wit_8 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "W" ) )) # Int64  |->_)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (4 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 4) ”
.

Definition solver_safety_wit_9 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "H" ) )) # Int64  |-> (h - (4 * i ) ))
  **  ((( &( "W" ) )) # Int64  |-> (w - (4 * i ) ))
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((total + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) )) ”
.

Definition solver_safety_wit_10 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "H" ) )) # Int64  |-> (h - (4 * i ) ))
  **  ((( &( "W" ) )) # Int64  |-> (w - (4 * i ) ))
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 )) ”
.

Definition solver_safety_wit_11 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "H" ) )) # Int64  |-> (h - (4 * i ) ))
  **  ((( &( "W" ) )) # Int64  |-> (w - (4 * i ) ))
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) )) ”
.

Definition solver_safety_wit_12 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "H" ) )) # Int64  |-> (h - (4 * i ) ))
  **  ((( &( "W" ) )) # Int64  |-> (w - (4 * i ) ))
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (((w - (4 * i ) ) + (h - (4 * i ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((w - (4 * i ) ) + (h - (4 * i ) ) )) ”
.

Definition solver_safety_wit_13 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "H" ) )) # Int64  |-> (h - (4 * i ) ))
  **  ((( &( "W" ) )) # Int64  |-> (w - (4 * i ) ))
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_14 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "H" ) )) # Int64  |-> (h - (4 * i ) ))
  **  ((( &( "W" ) )) # Int64  |-> (w - (4 * i ) ))
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> total)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition solver_safety_wit_15 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> (total + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "h" ) )) # Int  |-> h)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int64  |-> (total + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (w: Z) (h: Z) (k: Z)  (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))),
  TT && emp 
|--
  “ (3 <= w) ”
  &&  “ (w <= 100) ”
  &&  “ (3 <= h) ”
  &&  “ (h <= 100) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 25) ”
  &&  “ ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (0 = (((2 * 0 ) * ((w + h ) - 2 ) ) - ((8 * 0 ) * (0 - 1 ) ) )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10000) ”
  &&  emp
) \/
(
forall (w: Z) (h: Z) (k: Z)  (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))),
  TT && emp 
|--
  “ (k <= 25) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (w: Z) (h: Z) (k: Z)  (PreH1 : (3 <= w)) (PreH2 : (w <= 100)) (PreH3 : (3 <= h)) (PreH4 : (h <= 100)) (PreH5 : (1 <= k)) (PreH6 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))),
  (k <= 25)
.

Definition solver_entail_wit_2 :=
(
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  TT && emp 
|--
  “ (3 <= w) ”
  &&  “ (w <= 100) ”
  &&  “ (3 <= h) ”
  &&  “ (h <= 100) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 25) ”
  &&  “ ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 )) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= k) ”
  &&  “ ((total + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ) = (((2 * (i + 1 ) ) * ((w + h ) - 2 ) ) - ((8 * (i + 1 ) ) * ((i + 1 ) - 1 ) ) )) ”
  &&  “ (0 <= (total + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) )) ”
  &&  “ ((total + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ) <= 10000) ”
  &&  emp
) \/
(
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  TT && emp 
|--
  “ (((((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ) + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ) <= 10000) ”
  &&  “ (0 <= ((((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ) + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) )) ”
  &&  “ (((((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ) + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ) = (((2 * (i + 1 ) ) * ((w + h ) - 2 ) ) - ((8 * (i + 1 ) ) * ((i + 1 ) - 1 ) ) )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  (((((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ) + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ) <= 10000)
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  (0 <= ((((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ) + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ))
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i < k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  (((((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ) + ((2 * ((w - (4 * i ) ) + (h - (4 * i ) ) ) ) - 4 ) ) = (((2 * (i + 1 ) ) * ((w + h ) - 2 ) ) - ((8 * (i + 1 ) ) * ((i + 1 ) - 1 ) ) ))
.

Definition solver_return_wit_1 :=
(
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i >= k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  TT && emp 
|--
  “ (Spec w h k total ) ”
  &&  emp
) \/
(
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i >= k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  TT && emp 
|--
  “ (Spec w h k (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ) ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (w: Z) (h: Z) (k: Z) (i: Z) (total: Z)  (PreH1 : (i >= k)) (PreH2 : (3 <= w)) (PreH3 : (w <= 100)) (PreH4 : (3 <= h)) (PreH5 : (h <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k <= 25)) (PreH8 : ((Z.mul (4) (k)) <= ((Z.min (w) (h)) + 1 ))) (PreH9 : (0 <= i)) (PreH10 : (i <= k)) (PreH11 : (total = (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ))) (PreH12 : (0 <= total)) (PreH13 : (total <= 10000)),
  (Spec w h k (((2 * i ) * ((w + h ) - 2 ) ) - ((8 * i ) * (i - 1 ) ) ) )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.

End VC_Correct.
