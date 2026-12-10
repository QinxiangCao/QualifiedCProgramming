From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64; i32; i64;  * i64;  * i64], void)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32; i64;  * i64;  * i64], void)%ctype
  (fun '((_ as a), ((_ as n), ((_ as k), ((_ as out), (_ as coef))))) =>
  (“ (0 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_full coef n )))
  (fun '((_ as a), ((_ as n), ((_ as k), ((_ as out), (_ as coef))))) (_ : unit) =>
(orp
  (EX (out_spec: (@list Z)) ,
  “ (Spec k values out_spec ) ”
  &&  “ (k = 0) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full out n out_spec )
  **  (Int64Array.undef_full coef n ))
  (EX (out_spec_2: (@list Z)) ,
  “ (Spec k values out_spec_2 ) ”
  &&  “ (k <> 0) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full out n out_spec_2 )
  **  (Int64Array.full_shape coef n ))))
  F.
End solver.
Module power.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as b), (_ as e)) =>
  (“ (0 <= b) ”
  &&  “ (b < 1000000007) ”
  &&  “ (0 <= e) ”
  &&  “ (e <= 1000000007) ”
  &&  emp))
  (fun '((_ as b), (_ as e)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModPower b e retval ) ”
  &&  emp))
  F.
End power.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module power.
Definition default : Assertion :=
  func_ptr_spec ( &( "power" ) ) Specs.power.default.
End power.
End FnPtrSpec.

(*----- Function power -----*)

Definition power_safety_wit_1 :=
forall (b: Z) (e: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)),
  ((( &( "r" ) )) # Int64  |->_)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "e" ) )) # Int64  |-> e)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition power_safety_wit_2 :=
forall (b: Z) (e: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)),
  ((( &( "r" ) )) # Int64  |-> 1)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "e" ) )) # Int64  |-> e)
|--
  “ ((b <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition power_safety_wit_3 :=
forall (b: Z) (e: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)),
  ((( &( "r" ) )) # Int64  |-> 1)
  **  ((( &( "b" ) )) # Int64  |-> b)
  **  ((( &( "e" ) )) # Int64  |-> e)
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition power_safety_wit_4 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition power_safety_wit_5 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (((r * b_2 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition power_safety_wit_6 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ ((r * b_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (r * b_2 )) ”
.

Definition power_safety_wit_7 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition power_safety_wit_8 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> ((r * b_2 ) % ( 1000000007 ) ))
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (((b_2 * b_2 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition power_safety_wit_9 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> ((r * b_2 ) % ( 1000000007 ) ))
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ ((b_2 * b_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (b_2 * b_2 )) ”
.

Definition power_safety_wit_10 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> ((r * b_2 ) % ( 1000000007 ) ))
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition power_safety_wit_11 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (((b_2 * b_2 ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition power_safety_wit_12 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ ((b_2 * b_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (b_2 * b_2 )) ”
.

Definition power_safety_wit_13 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  ((( &( "b" ) )) # Int64  |-> b_2)
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition power_safety_wit_14 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  ((( &( "b" ) )) # Int64  |-> ((b_2 * b_2 ) % ( 1000000007 ) ))
  **  ((( &( "r" ) )) # Int64  |-> ((r * b_2 ) % ( 1000000007 ) ))
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (0 <= e_2) ”
  &&  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition power_safety_wit_15 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  ((( &( "b" ) )) # Int64  |-> ((b_2 * b_2 ) % ( 1000000007 ) ))
  **  ((( &( "r" ) )) # Int64  |-> ((r * b_2 ) % ( 1000000007 ) ))
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition power_safety_wit_16 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  ((( &( "b" ) )) # Int64  |-> ((b_2 * b_2 ) % ( 1000000007 ) ))
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (0 <= e_2) ”
  &&  “ (1 <= 63) ”
  &&  “ (0 <= 1) ”
.

Definition power_safety_wit_17 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  ((( &( "b" ) )) # Int64  |-> ((b_2 * b_2 ) % ( 1000000007 ) ))
  **  ((( &( "r" ) )) # Int64  |-> r)
  **  ((( &( "e" ) )) # Int64  |-> e_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition power_entail_wit_1 :=
(
forall (b: Z) (e: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)),
  TT && emp 
|--
  “ (0 <= b) ”
  &&  “ (b < 1000000007) ”
  &&  “ (0 <= e) ”
  &&  “ (e <= 1000000007) ”
  &&  “ (0 <= (b % ( 1000000007 ) )) ”
  &&  “ ((b % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < 1000000007) ”
  &&  “ (0 <= e) ”
  &&  “ (e <= e) ”
  &&  “ (PowerLoopState b e 1 (b % ( 1000000007 ) ) e ) ”
  &&  emp
) \/
(
forall (b: Z) (e: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)),
  TT && emp 
|--
  “ (PowerLoopState b e 1 (b % ( 1000000007 ) ) e ) ”
  &&  “ ((b % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= (b % ( 1000000007 ) )) ”
  &&  emp
).

Definition power_entail_wit_1_split_goal_1 :=
forall (b: Z) (e: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)),
  (PowerLoopState b e 1 (b % ( 1000000007 ) ) e )
.

Definition power_entail_wit_1_split_goal_2 :=
forall (b: Z) (e: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)),
  ((b % ( 1000000007 ) ) < 1000000007)
.

Definition power_entail_wit_1_split_goal_3 :=
forall (b: Z) (e: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)),
  (0 <= (b % ( 1000000007 ) ))
.

Definition power_entail_wit_2_1 :=
(
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  TT && emp 
|--
  “ (0 <= b) ”
  &&  “ (b < 1000000007) ”
  &&  “ (0 <= e) ”
  &&  “ (e <= 1000000007) ”
  &&  “ (0 <= ((b_2 * b_2 ) % ( 1000000007 ) )) ”
  &&  “ (((b_2 * b_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((r * b_2 ) % ( 1000000007 ) )) ”
  &&  “ (((r * b_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= (Z.shiftr e_2 1)) ”
  &&  “ ((Z.shiftr e_2 1) <= e) ”
  &&  “ (PowerLoopState b e ((r * b_2 ) % ( 1000000007 ) ) ((b_2 * b_2 ) % ( 1000000007 ) ) (Z.shiftr e_2 1) ) ”
  &&  emp
) \/
(
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  TT && emp 
|--
  “ (PowerLoopState b e ((r * b_2 ) % ( 1000000007 ) ) ((b_2 * b_2 ) % ( 1000000007 ) ) (Z.shiftr e_2 1) ) ”
  &&  “ ((Z.shiftr e_2 1) <= e) ”
  &&  “ (0 <= (Z.shiftr e_2 1)) ”
  &&  “ (((r * b_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((r * b_2 ) % ( 1000000007 ) )) ”
  &&  “ (((b_2 * b_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((b_2 * b_2 ) % ( 1000000007 ) )) ”
  &&  emp
).

Definition power_entail_wit_2_1_split_goal_1 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  (PowerLoopState b e ((r * b_2 ) % ( 1000000007 ) ) ((b_2 * b_2 ) % ( 1000000007 ) ) (Z.shiftr e_2 1) )
.

Definition power_entail_wit_2_1_split_goal_2 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  ((Z.shiftr e_2 1) <= e)
.

Definition power_entail_wit_2_1_split_goal_3 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  (0 <= (Z.shiftr e_2 1))
.

Definition power_entail_wit_2_1_split_goal_4 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  (((r * b_2 ) % ( 1000000007 ) ) < 1000000007)
.

Definition power_entail_wit_2_1_split_goal_5 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  (0 <= ((r * b_2 ) % ( 1000000007 ) ))
.

Definition power_entail_wit_2_1_split_goal_6 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  (((b_2 * b_2 ) % ( 1000000007 ) ) < 1000000007)
.

Definition power_entail_wit_2_1_split_goal_7 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) <> 0)),
  (0 <= ((b_2 * b_2 ) % ( 1000000007 ) ))
.

Definition power_entail_wit_2_2 :=
(
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  TT && emp 
|--
  “ (0 <= b) ”
  &&  “ (b < 1000000007) ”
  &&  “ (0 <= e) ”
  &&  “ (e <= 1000000007) ”
  &&  “ (0 <= ((b_2 * b_2 ) % ( 1000000007 ) )) ”
  &&  “ (((b_2 * b_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= r) ”
  &&  “ (r < 1000000007) ”
  &&  “ (0 <= (Z.shiftr e_2 1)) ”
  &&  “ ((Z.shiftr e_2 1) <= e) ”
  &&  “ (PowerLoopState b e r ((b_2 * b_2 ) % ( 1000000007 ) ) (Z.shiftr e_2 1) ) ”
  &&  emp
) \/
(
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  TT && emp 
|--
  “ (PowerLoopState b e r ((b_2 * b_2 ) % ( 1000000007 ) ) (Z.shiftr e_2 1) ) ”
  &&  “ ((Z.shiftr e_2 1) <= e) ”
  &&  “ (0 <= (Z.shiftr e_2 1)) ”
  &&  “ (((b_2 * b_2 ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((b_2 * b_2 ) % ( 1000000007 ) )) ”
  &&  emp
).

Definition power_entail_wit_2_2_split_goal_1 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  (PowerLoopState b e r ((b_2 * b_2 ) % ( 1000000007 ) ) (Z.shiftr e_2 1) )
.

Definition power_entail_wit_2_2_split_goal_2 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  ((Z.shiftr e_2 1) <= e)
.

Definition power_entail_wit_2_2_split_goal_3 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  (0 <= (Z.shiftr e_2 1))
.

Definition power_entail_wit_2_2_split_goal_4 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  (((b_2 * b_2 ) % ( 1000000007 ) ) < 1000000007)
.

Definition power_entail_wit_2_2_split_goal_5 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 <> 0)) (PreH13 : ((Z.land e_2 1) = 0)),
  (0 <= ((b_2 * b_2 ) % ( 1000000007 ) ))
.

Definition power_return_wit_1 :=
(
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 = 0)),
  TT && emp 
|--
  “ (0 <= r) ”
  &&  “ (r < 1000000007) ”
  &&  “ (ModPower b e r ) ”
  &&  emp
) \/
(
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 = 0)),
  TT && emp 
|--
  “ (ModPower b e r ) ”
  &&  emp
).

Definition power_return_wit_1_split_goal_1 :=
forall (b: Z) (e: Z) (b_2: Z) (r: Z) (e_2: Z)  (PreH1 : (0 <= b)) (PreH2 : (b < 1000000007)) (PreH3 : (0 <= e)) (PreH4 : (e <= 1000000007)) (PreH5 : (0 <= b_2)) (PreH6 : (b_2 < 1000000007)) (PreH7 : (0 <= r)) (PreH8 : (r < 1000000007)) (PreH9 : (0 <= e_2)) (PreH10 : (e_2 <= e)) (PreH11 : (PowerLoopState b e r b_2 e_2 )) (PreH12 : (e_2 = 0)),
  (ModPower b e r )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z)  (PreH1 : (0 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_full coef n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z)  (PreH1 : (k = 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_full coef n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (Int64Array.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (((Znth i values 0) % ( 1000000007 ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_full coef n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (Int64Array.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (((Znth i values 0) % ( 1000000007 ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.undef_full coef n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
  **  (Int64Array.undef_full coef n )
|--
  “ (((Znth i values 0) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (Int64Array.full a n values )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
  **  (Int64Array.undef_full coef n )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z)  (PreH1 : (k <> 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_full coef n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z)  (PreH1 : (k <> 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_full coef n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z)  (PreH1 : (k <> 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  ((( &( "d" ) )) # Int  |->_)
  **  (((coef + (0 * sizeof(INT64)))) # Int64  |-> 1)
  **  (Int64Array.undef_seg coef 1 n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 (d + 1 ) ((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg coef (d + 1 ) n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 (d + 1 ) ((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg coef (d + 1 ) n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition solver_safety_wit_13 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval )) ”
).

Definition solver_safety_wit_13_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) <= INT64_MAX) ”
.

Definition solver_safety_wit_13_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((INT64_MIN) <= (((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval )) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition solver_safety_wit_15 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) )) ”
).

Definition solver_safety_wit_15_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_15_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((INT64_MIN) <= (((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) )) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((((k - 1 ) + d ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (((k - 1 ) + d ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((k - 1 ) + d )) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((k - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (k - 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (((Znth ((d - 1 ) - 0 ) coefficients 0) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((d - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d - 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition solver_safety_wit_23 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition solver_safety_wit_25 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition solver_safety_wit_26 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ ((1000000007 - 2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (1000000007 - 2 )) ”
.

Definition solver_safety_wit_27 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition solver_safety_wit_28 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_29 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition solver_safety_wit_30 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Z) (coefficients)) = d)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_31 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )),
  ((( &( "s" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_32 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_33 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) ))
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) ))
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition solver_safety_wit_36 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) )) ”
).

Definition solver_safety_wit_36_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_36_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((INT64_MIN) <= (s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) )) ”
.

Definition solver_safety_wit_37 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) )) ”
).

Definition solver_safety_wit_37_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_37_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((INT64_MIN) <= ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) )) ”
.

Definition solver_safety_wit_38 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (((Znth j values 0) <> (INT64_MIN)) \/ (1000000007 <> (-1))) ”
  &&  “ (1000000007 <> 0) ”
.

Definition solver_safety_wit_39 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ ((i - j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - j )) ”
.

Definition solver_safety_wit_40 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition solver_safety_wit_41 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Int64  |-> s)
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (1000000007 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1000000007) ”
.

Definition solver_safety_wit_42 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (s) ((@nil Z))))) )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_43 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (s) ((@nil Z))))) )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "coef" ) )) # Ptr  |-> coef)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z)  (PreH1 : (k = 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_full coef n )
|--
  EX (written: (@list Z)) ,
  “ (k = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (written)) = 0) ”
  &&  “ (IdentityPrefix values written ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.seg out 0 0 written )
  **  (Int64Array.undef_seg out 0 n )
  **  (Int64Array.undef_full coef n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  TT && emp 
|--
  “ (IdentityPrefix values (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  (IdentityPrefix values (@nil Z) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z)  (PreH1 : (k = 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (Int64Array.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (((Znth i values 0) % ( 1000000007 ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full coef n )
|--
  EX (written_2: (@list Z)) ,
  “ (k = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (written_2)) = (i + 1 )) ”
  &&  “ (IdentityPrefix values written_2 ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.seg out 0 (i + 1 ) written_2 )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.undef_full coef n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  TT && emp 
|--
  “ (IdentityPrefix values ((@app Z) (written) (((@cons Z) (((Znth i values 0) % ( 1000000007 ) )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (written) (((@cons Z) (((Znth i values 0) % ( 1000000007 ) )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (IdentityPrefix values ((@app Z) (written) (((@cons Z) (((Znth i values 0) % ( 1000000007 ) )) ((@nil Z))))) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (((@Zlength Z) (((@app Z) (written) (((@cons Z) (((Znth i values 0) % ( 1000000007 ) )) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z)  (PreH1 : (k <> 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  (((coef + (0 * sizeof(INT64)))) # Int64  |-> 1)
  **  (Int64Array.undef_seg coef 1 n )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
|--
  EX (coefficients: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (coefficients)) = 1) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < 1)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.seg coef 0 1 coefficients )
  **  (Int64Array.undef_seg coef 1 n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (coef: Z)  (PreH1 : (1 <= INT64_MAX)) (PreH2 : (1 >= INT64_MIN)) (PreH3 : (k <> 0)) (PreH4 : (0 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength Z) (values)))),
  (((coef + (0 * sizeof(INT64)))) # Int64  |-> 1)
|--
  EX (coefficients: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (((@Zlength Z) (coefficients)) = 1) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < 1)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients ) ”
  &&  (Int64Array.seg coef 0 1 coefficients )
).

Definition solver_entail_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (d < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Z) (coefficients)) = d)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients )),
  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.undef_seg coef d n )
|--
  EX (coefficients_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (1 <= d) ”
  &&  “ (d < n) ”
  &&  “ (((@Zlength Z) (coefficients_2)) = d) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients_2 0)) /\ ((Znth q coefficients_2 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients_2 ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.seg coef 0 d coefficients_2 )
  **  (Int64Array.undef_seg coef d n )
.

Definition solver_entail_wit_5 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 (d + 1 ) ((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))) )
  **  (Int64Array.undef_seg coef (d + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
|--
  EX (coefficients_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (1 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (coefficients_2)) = (d + 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (d + 1 ))) -> ((0 <= (Znth q coefficients_2 0)) /\ ((Znth q coefficients_2 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients_2 ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.seg coef 0 (d + 1 ) coefficients_2 )
  **  (Int64Array.undef_seg coef (d + 1 ) n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  TT && emp 
|--
  “ (CoefficientPrefix k ((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))) ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (d + 1 ))) -> ((0 <= (Znth q ((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))) 0)) /\ ((Znth q ((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))) 0) < 1000000007))) ”
  &&  “ (((@Zlength Z) (((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))))) = (d + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (CoefficientPrefix k ((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))) )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  forall (q : Z), (((0 <= q) /\ (q < (d + 1 ))) -> ((0 <= (Znth q ((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))) 0)) /\ ((Znth q ((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))) 0) < 1000000007)))
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (((@Zlength Z) (((@app Z) (coefficients) (((@cons Z) (((((((Znth ((d - 1 ) - 0 ) coefficients 0) % ( 1000000007 ) ) * (((k - 1 ) + d ) % ( 1000000007 ) ) ) % ( 1000000007 ) ) * retval ) % ( 1000000007 ) )) ((@nil Z))))))) = (d + 1 ))
.

Definition solver_entail_wit_6 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Z) (coefficients)) = d)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients )),
  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.undef_seg coef d n )
|--
  EX (coefficients_2: (@list Z))  (written: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (coefficients_2)) = n) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients_2 0)) /\ ((Znth q coefficients_2 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (written)) = 0) ”
  &&  “ (ConvolutionPrefix values coefficients_2 written ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients_2 )
  **  (Int64Array.seg out 0 0 written )
  **  (Int64Array.undef_seg out 0 n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Z) (coefficients)) = d)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients )),
  TT && emp 
|--
  “ (ConvolutionPrefix values coefficients (@nil Z) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007))) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Z) (coefficients)) = d)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients )),
  (ConvolutionPrefix values coefficients (@nil Z) )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Z) (coefficients)) = d)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_6_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (d >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (1 <= d)) (PreH9 : (d <= n)) (PreH10 : (((@Zlength Z) (coefficients)) = d)) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH12 : (CoefficientPrefix k coefficients )),
  forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))
.

Definition solver_entail_wit_7 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  EX (coefficients_2: (@list Z))  (written_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (coefficients_2)) = n) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients_2 0)) /\ ((Znth q coefficients_2 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (written_2)) = i) ”
  &&  “ (ConvolutionPrefix values coefficients_2 written_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1000000007) ”
  &&  “ (ConvolutionAccumulator values coefficients_2 i 0 0 ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients_2 )
  **  (Int64Array.seg out 0 i written_2 )
  **  (Int64Array.undef_seg out i n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )),
  TT && emp 
|--
  “ (ConvolutionAccumulator values coefficients i 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )),
  (ConvolutionAccumulator values coefficients i 0 0 )
.

Definition solver_entail_wit_8 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  EX (coefficients_2: (@list Z))  (written_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (coefficients_2)) = n) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients_2 0)) /\ ((Znth q coefficients_2 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (written_2)) = i) ”
  &&  “ (ConvolutionPrefix values coefficients_2 written_2 ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) )) ”
  &&  “ (((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (ConvolutionAccumulator values coefficients_2 i (j + 1 ) ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) ) ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients_2 )
  **  (Int64Array.seg out 0 i written_2 )
  **  (Int64Array.undef_seg out i n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  TT && emp 
|--
  “ (ConvolutionAccumulator values coefficients i (j + 1 ) ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) ) ) ”
  &&  “ (((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) ) < 1000000007) ”
  &&  “ (0 <= ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) )) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (ConvolutionAccumulator values coefficients i (j + 1 ) ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) ) )
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) ) < 1000000007)
.

Definition solver_entail_wit_8_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (0 <= ((s + ((Znth (i - j ) coefficients 0) * ((Znth j values 0) % ( 1000000007 ) ) ) ) % ( 1000000007 ) ))
.

Definition solver_entail_wit_9 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.seg out 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (s) ((@nil Z))))) )
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
|--
  EX (coefficients_2: (@list Z))  (written_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (coefficients_2)) = n) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients_2 0)) /\ ((Znth q coefficients_2 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (written_2)) = (i + 1 )) ”
  &&  “ (ConvolutionPrefix values coefficients_2 written_2 ) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients_2 )
  **  (Int64Array.seg out 0 (i + 1 ) written_2 )
  **  (Int64Array.undef_seg out (i + 1 ) n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  TT && emp 
|--
  “ (ConvolutionPrefix values coefficients ((@app Z) (written) (((@cons Z) (s) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (written) (((@cons Z) (s) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (ConvolutionPrefix values coefficients ((@app Z) (written) (((@cons Z) (s) ((@nil Z))))) )
.

Definition solver_entail_wit_9_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (((@Zlength Z) (((@app Z) (written) (((@cons Z) (s) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (Int64Array.full a n values )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
  **  (Int64Array.undef_full coef n )
|--
  EX (out_spec: (@list Z)) ,
  “ (Spec k values out_spec ) ”
  &&  “ (k = 0) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full out n out_spec )
  **  (Int64Array.undef_full coef n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  TT && emp 
|--
  “ (Spec 0 values written ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (Spec 0 values written )
.

Definition solver_return_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  EX (out_spec: (@list Z)) ,
  “ (Spec k values out_spec ) ”
  &&  “ (k <> 0) ”
  &&  (Int64Array.full a n values )
  **  (Int64Array.full out n out_spec )
  **  (Int64Array.full_shape coef n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )),
  (Int64Array.full coef n coefficients )
|--
  “ (Spec k values written ) ”
  &&  (Int64Array.full_shape coef n )
).

Definition solver_return_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )),
  (Int64Array.full coef n coefficients )
|--
  “ (Spec k values written ) ”
.

Definition solver_return_wit_2_split_goal_spatial :=
forall (values: (@list Z)) (n: Z) (k: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )),
  (Int64Array.full coef n coefficients )
|--
  (Int64Array.full_shape coef n )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (Int64Array.full a n values )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
  **  (Int64Array.undef_full coef n )
|--
  “ (i < n) ”
  &&  “ (k = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (written)) = i) ”
  &&  “ (IdentityPrefix values written ) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
  **  (Int64Array.undef_full coef n )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (k = 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (written)) = i)) (PreH10 : (IdentityPrefix values written )),
  (Int64Array.full a n values )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
  **  (Int64Array.undef_full coef n )
|--
  “ (i < n) ”
  &&  “ (k = 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (written)) = i) ”
  &&  “ (IdentityPrefix values written ) ”
  &&  (((out + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_full coef n )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z)  (PreH1 : (k <> 0)) (PreH2 : (0 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_full coef n )
|--
  “ (k <> 0) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (((coef + (0 * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg coef 1 n )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (1 <= d) ”
  &&  “ (d < n) ”
  &&  “ (((@Zlength Z) (coefficients)) = d) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients ) ”
  &&  (((coef + ((d - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth ((d - 1 ) - 0 ) coefficients 0))
  **  (Int64Array.missing_i coef (d - 1 ) 0 d coefficients )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH7 : (1 <= d)) (PreH8 : (d < n)) (PreH9 : (((@Zlength Z) (coefficients)) = d)) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH11 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (0 <= d) ”
  &&  “ (d < 1000000007) ”
  &&  “ (0 <= (1000000007 - 2 )) ”
  &&  “ ((1000000007 - 2 ) <= 1000000007) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (1 <= d) ”
  &&  “ (d < n) ”
  &&  “ (((@Zlength Z) (coefficients)) = d) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients ) ”
  &&  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 1000000007)) (PreH3 : (ModPower d (1000000007 - 2 ) retval )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (n = ((@Zlength Z) (values)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH10 : (1 <= d)) (PreH11 : (d < n)) (PreH12 : (((@Zlength Z) (coefficients)) = d)) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH14 : (CoefficientPrefix k coefficients )),
  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
  **  (Int64Array.undef_seg coef d n )
|--
  “ (0 <= retval) ”
  &&  “ (retval < 1000000007) ”
  &&  “ (ModPower d (1000000007 - 2 ) retval ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (1 <= d) ”
  &&  “ (d < n) ”
  &&  “ (((@Zlength Z) (coefficients)) = d) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < d)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients ) ”
  &&  (((coef + (d * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg coef (d + 1 ) n )
  **  (Int64Array.seg coef 0 d coefficients )
  **  (Int64Array.full a n values )
  **  (Int64Array.undef_full out n )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (j <= i) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (coefficients)) = n) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (written)) = i) ”
  &&  “ (ConvolutionPrefix values coefficients written ) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (i + 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < 1000000007) ”
  &&  “ (ConvolutionAccumulator values coefficients i j s ) ”
  &&  (((coef + ((i - j ) * sizeof(INT64)))) # Int64  |-> (Znth (i - j ) coefficients 0))
  **  (Int64Array.missing_i coef (i - j ) 0 n coefficients )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j <= i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full coef n coefficients )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (j <= i) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (coefficients)) = n) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (written)) = i) ”
  &&  “ (ConvolutionPrefix values coefficients written ) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (i + 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < 1000000007) ”
  &&  “ (ConvolutionAccumulator values coefficients i j s ) ”
  &&  (((a + (j * sizeof(INT64)))) # Int64  |-> (Znth j values 0))
  **  (Int64Array.missing_i a j 0 n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
.

Definition solver_partial_solve_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (out: Z) (coef: Z) (coefficients: (@list Z)) (written: (@list Z)) (i: Z) (j: Z) (s: Z)  (PreH1 : (j > i)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000)))) (PreH8 : (((@Zlength Z) (coefficients)) = n)) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007)))) (PreH10 : (CoefficientPrefix k coefficients )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (((@Zlength Z) (written)) = i)) (PreH14 : (ConvolutionPrefix values coefficients written )) (PreH15 : (0 <= j)) (PreH16 : (j <= (i + 1 ))) (PreH17 : (0 <= s)) (PreH18 : (s < 1000000007)) (PreH19 : (ConvolutionAccumulator values coefficients i j s )),
  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
  **  (Int64Array.undef_seg out i n )
|--
  “ (j > i) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q values 0)) /\ ((Znth q values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (coefficients)) = n) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= (Znth q coefficients 0)) /\ ((Znth q coefficients 0) < 1000000007))) ”
  &&  “ (CoefficientPrefix k coefficients ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (written)) = i) ”
  &&  “ (ConvolutionPrefix values coefficients written ) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= (i + 1 )) ”
  &&  “ (0 <= s) ”
  &&  “ (s < 1000000007) ”
  &&  “ (ConvolutionAccumulator values coefficients i j s ) ”
  &&  (((out + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg out (i + 1 ) n )
  **  (Int64Array.full a n values )
  **  (Int64Array.full coef n coefficients )
  **  (Int64Array.seg out 0 i written )
.

Module Type VC_Correct.


Axiom proof_of_power_safety_wit_1 : power_safety_wit_1.
Axiom proof_of_power_safety_wit_2 : power_safety_wit_2.
Axiom proof_of_power_safety_wit_3 : power_safety_wit_3.
Axiom proof_of_power_safety_wit_4 : power_safety_wit_4.
Axiom proof_of_power_safety_wit_5 : power_safety_wit_5.
Axiom proof_of_power_safety_wit_6 : power_safety_wit_6.
Axiom proof_of_power_safety_wit_7 : power_safety_wit_7.
Axiom proof_of_power_safety_wit_8 : power_safety_wit_8.
Axiom proof_of_power_safety_wit_9 : power_safety_wit_9.
Axiom proof_of_power_safety_wit_10 : power_safety_wit_10.
Axiom proof_of_power_safety_wit_11 : power_safety_wit_11.
Axiom proof_of_power_safety_wit_12 : power_safety_wit_12.
Axiom proof_of_power_safety_wit_13 : power_safety_wit_13.
Axiom proof_of_power_safety_wit_14 : power_safety_wit_14.
Axiom proof_of_power_safety_wit_15 : power_safety_wit_15.
Axiom proof_of_power_safety_wit_16 : power_safety_wit_16.
Axiom proof_of_power_safety_wit_17 : power_safety_wit_17.
Axiom proof_of_power_entail_wit_1 : power_entail_wit_1.
Axiom proof_of_power_entail_wit_2_1 : power_entail_wit_2_1.
Axiom proof_of_power_entail_wit_2_2 : power_entail_wit_2_2.
Axiom proof_of_power_return_wit_1 : power_return_wit_1.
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
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.

End VC_Correct.
