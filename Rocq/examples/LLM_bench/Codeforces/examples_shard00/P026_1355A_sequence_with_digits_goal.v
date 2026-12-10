From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P026_1355A_sequence_with_digits_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
ALL (a1: Z),
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as k)) =>
  (“ (1 <= a1) ”
  &&  “ (a1 <= 1000000000000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 10000000000000000) ”
  &&  “ (a = a1) ”
  &&  emp))
  (fun '((_ as a), (_ as k)) retval =>
  (“ (Spec a1 k retval ) ”
  &&  emp))
  F.
End solver.
Module step.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ (1 <= x) ”
  &&  “ (x <= 1810000000000000000) ”
  &&  emp))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 81) ”
  &&  “ (DigitRecurrenceStep x (x + retval ) ) ”
  &&  emp))
  F.
End step.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module step.
Definition default : Assertion :=
  func_ptr_spec ( &( "step" ) ) Specs.step.default.
End step.
End FnPtrSpec.

(*----- Function step -----*)

Definition step_safety_wit_1 :=
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)),
  ((( &( "mx" ) )) # Int  |->_)
  **  ((( &( "mn" ) )) # Int  |-> 9)
  **  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition step_safety_wit_2 :=
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)),
  ((( &( "mn" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int64  |-> x)
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition step_safety_wit_3 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : (0 <= mn)) (PreH6 : (mn <= 9)) (PreH7 : (0 <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx )) (PreH10 : (x_2 <> 0)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "mx" ) )) # Int  |-> mx)
|--
  “ ((x_2 <> (INT64_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition step_safety_wit_4 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : (0 <= mn)) (PreH6 : (mn <= 9)) (PreH7 : (0 <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx )) (PreH10 : (x_2 <> 0)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "mx" ) )) # Int  |-> mx)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition step_safety_wit_5 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : (0 <= mn)) (PreH6 : (mn <= 9)) (PreH7 : (0 <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx )) (PreH10 : (x_2 <> 0)),
  ((( &( "d" ) )) # Int  |-> (signed_last_nbits ((x_2 % ( 10 ) )) (32)))
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "mx" ) )) # Int  |-> mx)
|--
  “ ((x_2 <> (INT64_MIN)) \/ (10 <> (-1))) ”
  &&  “ (10 <> 0) ”
.

Definition step_safety_wit_6 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : (0 <= mn)) (PreH6 : (mn <= 9)) (PreH7 : (0 <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx )) (PreH10 : (x_2 <> 0)),
  ((( &( "d" ) )) # Int  |-> (signed_last_nbits ((x_2 % ( 10 ) )) (32)))
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "mx" ) )) # Int  |-> mx)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition step_safety_wit_7 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : (0 <= mn)) (PreH6 : (mn <= 9)) (PreH7 : (0 <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx )) (PreH10 : (x_2 = 0)),
  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "mn" ) )) # Int  |-> mn)
  **  ((( &( "mx" ) )) # Int  |-> mx)
|--
  “ ((mn * mx ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (mn * mx )) ”
.

Definition step_entail_wit_1 :=
(
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)),
  TT && emp 
|--
  “ (1 <= x) ”
  &&  “ (x <= 1810000000000000000) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= x) ”
  &&  “ (0 <= 9) ”
  &&  “ (9 <= 9) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 9) ”
  &&  “ (DigitScanState x x 9 0 ) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)),
  TT && emp 
|--
  “ (DigitScanState x x 9 0 ) ”
  &&  emp
).

Definition step_entail_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)),
  (DigitScanState x x 9 0 )
.

Definition step_entail_wit_2_1 :=
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  TT && emp 
|--
  “ (1 <= x) ”
  &&  “ (x <= 1810000000000000000) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  “ ((x_2 ÷ 10 ) <= x) ”
  &&  “ (0 <= (signed_last_nbits ((x_2 % ( 10 ) )) (32))) ”
  &&  “ ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= 9) ”
  &&  “ (0 <= (signed_last_nbits ((x_2 % ( 10 ) )) (32))) ”
  &&  “ ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= 9) ”
  &&  “ (DigitScanState x (x_2 ÷ 10 ) (signed_last_nbits ((x_2 % ( 10 ) )) (32)) (signed_last_nbits ((x_2 % ( 10 ) )) (32)) ) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  TT && emp 
|--
  “ (DigitScanState x (x_2 ÷ 10 ) (signed_last_nbits ((x_2 % ( 10 ) )) (32)) (signed_last_nbits ((x_2 % ( 10 ) )) (32)) ) ”
  &&  “ ((x_2 ÷ 10 ) <= x) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  emp
).

Definition step_entail_wit_2_1_split_goal_1 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  (DigitScanState x (x_2 ÷ 10 ) (signed_last_nbits ((x_2 % ( 10 ) )) (32)) (signed_last_nbits ((x_2 % ( 10 ) )) (32)) )
.

Definition step_entail_wit_2_1_split_goal_2 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  ((x_2 ÷ 10 ) <= x)
.

Definition step_entail_wit_2_1_split_goal_3 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  (0 <= (x_2 ÷ 10 ))
.

Definition step_entail_wit_2_2 :=
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  TT && emp 
|--
  “ (1 <= x) ”
  &&  “ (x <= 1810000000000000000) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  “ ((x_2 ÷ 10 ) <= x) ”
  &&  “ (0 <= mn) ”
  &&  “ (mn <= 9) ”
  &&  “ (0 <= (signed_last_nbits ((x_2 % ( 10 ) )) (32))) ”
  &&  “ ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= 9) ”
  &&  “ (DigitScanState x (x_2 ÷ 10 ) mn (signed_last_nbits ((x_2 % ( 10 ) )) (32)) ) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  TT && emp 
|--
  “ (DigitScanState x (x_2 ÷ 10 ) mn (signed_last_nbits ((x_2 % ( 10 ) )) (32)) ) ”
  &&  “ ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= 9) ”
  &&  “ ((x_2 ÷ 10 ) <= x) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  emp
).

Definition step_entail_wit_2_2_split_goal_1 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  (DigitScanState x (x_2 ÷ 10 ) mn (signed_last_nbits ((x_2 % ( 10 ) )) (32)) )
.

Definition step_entail_wit_2_2_split_goal_2 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= 9)
.

Definition step_entail_wit_2_2_split_goal_3 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  ((x_2 ÷ 10 ) <= x)
.

Definition step_entail_wit_2_2_split_goal_4 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) > mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  (0 <= (x_2 ÷ 10 ))
.

Definition step_entail_wit_2_3 :=
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  TT && emp 
|--
  “ (1 <= x) ”
  &&  “ (x <= 1810000000000000000) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  “ ((x_2 ÷ 10 ) <= x) ”
  &&  “ (0 <= (signed_last_nbits ((x_2 % ( 10 ) )) (32))) ”
  &&  “ ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= 9) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 9) ”
  &&  “ (DigitScanState x (x_2 ÷ 10 ) (signed_last_nbits ((x_2 % ( 10 ) )) (32)) mx ) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  TT && emp 
|--
  “ (DigitScanState x (x_2 ÷ 10 ) (signed_last_nbits ((x_2 % ( 10 ) )) (32)) mx ) ”
  &&  “ (0 <= (signed_last_nbits ((x_2 % ( 10 ) )) (32))) ”
  &&  “ ((x_2 ÷ 10 ) <= x) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  emp
).

Definition step_entail_wit_2_3_split_goal_1 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  (DigitScanState x (x_2 ÷ 10 ) (signed_last_nbits ((x_2 % ( 10 ) )) (32)) mx )
.

Definition step_entail_wit_2_3_split_goal_2 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  (0 <= (signed_last_nbits ((x_2 % ( 10 ) )) (32)))
.

Definition step_entail_wit_2_3_split_goal_3 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  ((x_2 ÷ 10 ) <= x)
.

Definition step_entail_wit_2_3_split_goal_4 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) < mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  (0 <= (x_2 ÷ 10 ))
.

Definition step_entail_wit_2_4 :=
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  TT && emp 
|--
  “ (1 <= x) ”
  &&  “ (x <= 1810000000000000000) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  “ ((x_2 ÷ 10 ) <= x) ”
  &&  “ (0 <= mn) ”
  &&  “ (mn <= 9) ”
  &&  “ (0 <= mx) ”
  &&  “ (mx <= 9) ”
  &&  “ (DigitScanState x (x_2 ÷ 10 ) mn mx ) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  TT && emp 
|--
  “ (DigitScanState x (x_2 ÷ 10 ) mn mx ) ”
  &&  “ ((x_2 ÷ 10 ) <= x) ”
  &&  “ (0 <= (x_2 ÷ 10 )) ”
  &&  emp
).

Definition step_entail_wit_2_4_split_goal_1 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  (DigitScanState x (x_2 ÷ 10 ) mn mx )
.

Definition step_entail_wit_2_4_split_goal_2 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  ((x_2 ÷ 10 ) <= x)
.

Definition step_entail_wit_2_4_split_goal_3 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) <= mx)) (PreH2 : ((signed_last_nbits ((x_2 % ( 10 ) )) (32)) >= mn)) (PreH3 : (1 <= x)) (PreH4 : (x <= 1810000000000000000)) (PreH5 : (0 <= x_2)) (PreH6 : (x_2 <= x)) (PreH7 : (0 <= mn)) (PreH8 : (mn <= 9)) (PreH9 : (0 <= mx)) (PreH10 : (mx <= 9)) (PreH11 : (DigitScanState x x_2 mn mx )) (PreH12 : (x_2 <> 0)),
  (0 <= (x_2 ÷ 10 ))
.

Definition step_return_wit_1 :=
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : (0 <= mn)) (PreH6 : (mn <= 9)) (PreH7 : (0 <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx )) (PreH10 : (x_2 = 0)),
  TT && emp 
|--
  “ (0 <= (mn * mx )) ”
  &&  “ ((mn * mx ) <= 81) ”
  &&  “ (DigitRecurrenceStep x (x + (mn * mx ) ) ) ”
  &&  emp
) \/
(
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : (0 <= mn)) (PreH6 : (mn <= 9)) (PreH7 : (0 <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx )) (PreH10 : (x_2 = 0)),
  TT && emp 
|--
  “ (DigitRecurrenceStep x (x + (mn * mx ) ) ) ”
  &&  emp
).

Definition step_return_wit_1_split_goal_1 :=
forall (x: Z) (x_2: Z) (mn: Z) (mx: Z)  (PreH1 : (1 <= x)) (PreH2 : (x <= 1810000000000000000)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 <= x)) (PreH5 : (0 <= mn)) (PreH6 : (mn <= 9)) (PreH7 : (0 <= mx)) (PreH8 : (mx <= 9)) (PreH9 : (DigitScanState x x_2 mn mx )) (PreH10 : (x_2 = 0)),
  (DigitRecurrenceStep x (x + (mn * mx ) ) )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (a1: Z) (a: Z) (k: Z)  (PreH1 : (1 <= a1)) (PreH2 : (a1 <= 1000000000000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 10000000000000000)) (PreH5 : (a = a1)),
  ((( &( "i" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Int64  |-> a)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval ) )) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2 )),
  ((( &( "add" ) )) # Int64  |-> retval)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "a" ) )) # Int64  |-> a_2)
|--
  “ ((a_2 + retval ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (a_2 + retval )) ”
.

Definition solver_safety_wit_3 :=
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval ) )) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2 )),
  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "a" ) )) # Int64  |-> (a_2 + retval ))
|--
  “ ((i + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval ) )) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2 )),
  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "i" ) )) # Int64  |-> i)
  **  ((( &( "a" ) )) # Int64  |-> (a_2 + retval ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (a1: Z) (a: Z) (k: Z)  (PreH1 : (1 <= a1)) (PreH2 : (a1 <= 1000000000000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 10000000000000000)) (PreH5 : (a = a1)),
  TT && emp 
|--
  “ (a = a1) ”
  &&  “ (1 <= a1) ”
  &&  “ (a1 <= 1000000000000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 10000000000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= k) ”
  &&  “ (a1 <= a) ”
  &&  “ (a <= (a1 + (81 * (1 - 1 ) ) )) ”
  &&  “ (a <= 1810000000000000000) ”
  &&  “ (SequencePrefix a1 1 a ) ”
  &&  emp
) \/
(
forall (a1: Z) (a: Z) (k: Z)  (PreH1 : (1 <= a1)) (PreH2 : (a1 <= 1000000000000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 10000000000000000)) (PreH5 : (a = a1)),
  TT && emp 
|--
  “ (SequencePrefix a1 1 a1 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (a1: Z) (a: Z) (k: Z)  (PreH1 : (1 <= a1)) (PreH2 : (a1 <= 1000000000000000000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 10000000000000000)) (PreH5 : (a = a1)),
  (SequencePrefix a1 1 a1 )
.

Definition solver_entail_wit_2 :=
(
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval ) )) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2 )),
  TT && emp 
|--
  “ (a = a1) ”
  &&  “ (1 <= a1) ”
  &&  “ (a1 <= 1000000000000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 10000000000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i < k) ”
  &&  “ (retval = 0) ”
  &&  “ (a1 <= a_2) ”
  &&  “ (a_2 <= (a1 + (81 * (i - 1 ) ) )) ”
  &&  “ (a_2 <= 1810000000000000000) ”
  &&  “ (SequencePrefix a1 i a_2 ) ”
  &&  “ (Spec a1 k a_2 ) ”
  &&  emp
) \/
(
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval ) )) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2 )),
  TT && emp 
|--
  “ (Spec a1 k a_2 ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval ) )) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2 )),
  (Spec a1 k a_2 )
.

Definition solver_entail_wit_3 :=
(
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval ) )) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2 )),
  TT && emp 
|--
  “ (a = a1) ”
  &&  “ (1 <= a1) ”
  &&  “ (a1 <= 1000000000000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 10000000000000000) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= k) ”
  &&  “ (a1 <= (a_2 + retval )) ”
  &&  “ ((a_2 + retval ) <= (a1 + (81 * ((i + 1 ) - 1 ) ) )) ”
  &&  “ ((a_2 + retval ) <= 1810000000000000000) ”
  &&  “ (SequencePrefix a1 (i + 1 ) (a_2 + retval ) ) ”
  &&  emp
) \/
(
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval ) )) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2 )),
  TT && emp 
|--
  “ (SequencePrefix a1 (i + 1 ) (a_2 + retval ) ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 81)) (PreH4 : (DigitRecurrenceStep a_2 (a_2 + retval ) )) (PreH5 : (i < k)) (PreH6 : (a = a1)) (PreH7 : (1 <= a1)) (PreH8 : (a1 <= 1000000000000000000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 10000000000000000)) (PreH11 : (1 <= i)) (PreH12 : (i <= k)) (PreH13 : (a1 <= a_2)) (PreH14 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH15 : (a_2 <= 1810000000000000000)) (PreH16 : (SequencePrefix a1 i a_2 )),
  (SequencePrefix a1 (i + 1 ) (a_2 + retval ) )
.

Definition solver_return_wit_1 :=
(
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z)  (PreH1 : (i >= k)) (PreH2 : (a = a1)) (PreH3 : (1 <= a1)) (PreH4 : (a1 <= 1000000000000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 10000000000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= k)) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2 )),
  TT && emp 
|--
  “ (Spec a1 k a_2 ) ”
  &&  emp
) \/
(
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z)  (PreH1 : (i >= k)) (PreH2 : (a = a1)) (PreH3 : (1 <= a1)) (PreH4 : (a1 <= 1000000000000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 10000000000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= k)) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2 )),
  TT && emp 
|--
  “ (Spec a1 k a_2 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z)  (PreH1 : (i >= k)) (PreH2 : (a = a1)) (PreH3 : (1 <= a1)) (PreH4 : (a1 <= 1000000000000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 10000000000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= k)) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2 )),
  (Spec a1 k a_2 )
.

Definition solver_return_wit_2 :=
forall (a1: Z) (a: Z) (k: Z) (i: Z) (add: Z) (a_2: Z)  (PreH1 : (a = a1)) (PreH2 : (1 <= a1)) (PreH3 : (a1 <= 1000000000000000000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 10000000000000000)) (PreH6 : (1 <= i)) (PreH7 : (i < k)) (PreH8 : (add = 0)) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2 )) (PreH13 : (Spec a1 k a_2 )),
  TT && emp 
|--
  “ (Spec a1 k a_2 ) ”
  &&  emp
.

Definition solver_partial_solve_wit_1 :=
forall (a1: Z) (a: Z) (k: Z) (i: Z) (a_2: Z)  (PreH1 : (i < k)) (PreH2 : (a = a1)) (PreH3 : (1 <= a1)) (PreH4 : (a1 <= 1000000000000000000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 10000000000000000)) (PreH7 : (1 <= i)) (PreH8 : (i <= k)) (PreH9 : (a1 <= a_2)) (PreH10 : (a_2 <= (a1 + (81 * (i - 1 ) ) ))) (PreH11 : (a_2 <= 1810000000000000000)) (PreH12 : (SequencePrefix a1 i a_2 )),
  TT && emp 
|--
  “ (1 <= a_2) ”
  &&  “ (a_2 <= 1810000000000000000) ”
  &&  “ (i < k) ”
  &&  “ (a = a1) ”
  &&  “ (1 <= a1) ”
  &&  “ (a1 <= 1000000000000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 10000000000000000) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= k) ”
  &&  “ (a1 <= a_2) ”
  &&  “ (a_2 <= (a1 + (81 * (i - 1 ) ) )) ”
  &&  “ (a_2 <= 1810000000000000000) ”
  &&  “ (SequencePrefix a1 i a_2 ) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_step_safety_wit_1 : step_safety_wit_1.
Axiom proof_of_step_safety_wit_2 : step_safety_wit_2.
Axiom proof_of_step_safety_wit_3 : step_safety_wit_3.
Axiom proof_of_step_safety_wit_4 : step_safety_wit_4.
Axiom proof_of_step_safety_wit_5 : step_safety_wit_5.
Axiom proof_of_step_safety_wit_6 : step_safety_wit_6.
Axiom proof_of_step_safety_wit_7 : step_safety_wit_7.
Axiom proof_of_step_entail_wit_1 : step_entail_wit_1.
Axiom proof_of_step_entail_wit_2_1 : step_entail_wit_2_1.
Axiom proof_of_step_entail_wit_2_2 : step_entail_wit_2_2.
Axiom proof_of_step_entail_wit_2_3 : step_entail_wit_2_3.
Axiom proof_of_step_entail_wit_2_4 : step_entail_wit_2_4.
Axiom proof_of_step_return_wit_1 : step_return_wit_1.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
