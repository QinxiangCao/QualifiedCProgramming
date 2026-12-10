From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as p), ((_ as x), (_ as y))) =>
  (“ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= x) ”
  &&  “ (x <= 20000) ”
  &&  “ (Pre p x y ) ”
  &&  emp))
  (fun '((_ as p), ((_ as x), (_ as y))) retval =>
  (“ (Spec p x y retval ) ”
  &&  emp))
  F.
End solver.
Module wins.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as place), (_ as score)) =>
  (“ (26 <= place) ”
  &&  “ (place <= 500) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= INT_MAX) ”
  &&  emp))
  (fun '((_ as place), (_ as score)) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (ShirtSelection score place ) ”
  &&  emp)
  (“ (retval = 0) ”
  &&  “ (NoShirtSelection score place ) ”
  &&  emp)))
  F.
End wins.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module wins.
Definition default : Assertion :=
  func_ptr_spec ( &( "wins" ) ) Specs.wins.default.
End wins.
End FnPtrSpec.

(*----- Function wins -----*)

Definition wins_safety_wit_1 :=
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  ((( &( "z" ) )) # Int  |->_)
  **  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (((score ÷ 50 ) <> (INT_MIN)) \/ (475 <> (-1))) ”
  &&  “ (475 <> 0) ”
.

Definition wins_safety_wit_2 :=
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  ((( &( "z" ) )) # Int  |->_)
  **  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((score <> (INT_MIN)) \/ (50 <> (-1))) ”
  &&  “ (50 <> 0) ”
.

Definition wins_safety_wit_3 :=
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  ((( &( "z" ) )) # Int  |->_)
  **  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (50 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 50) ”
.

Definition wins_safety_wit_4 :=
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  ((( &( "z" ) )) # Int  |->_)
  **  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (475 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 475) ”
.

Definition wins_safety_wit_5 :=
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "z" ) )) # Int  |-> ((score ÷ 50 ) % ( 475 ) ))
  **  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition wins_safety_wit_6 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= 25)) (PreH7 : (0 <= z)) (PreH8 : (z < 475)) (PreH9 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ (25 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 25) ”
.

Definition wins_safety_wit_7 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ ((((z * 96 ) + 42 ) <> (INT_MIN)) \/ (475 <> (-1))) ”
  &&  “ (475 <> 0) ”
.

Definition wins_safety_wit_8 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ (((z * 96 ) + 42 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((z * 96 ) + 42 )) ”
.

Definition wins_safety_wit_9 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ ((z * 96 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z * 96 )) ”
.

Definition wins_safety_wit_10 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ (96 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 96) ”
.

Definition wins_safety_wit_11 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ (42 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 42) ”
.

Definition wins_safety_wit_12 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ (475 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 475) ”
.

Definition wins_safety_wit_13 :=
(
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> (((z * 96 ) + 42 ) % ( 475 ) ))
|--
  “ (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((z * 96 ) + 42 ) % ( 475 ) ) + 26 )) ”
) \/
(
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> (((z * 96 ) + 42 ) % ( 475 ) ))
|--
  “ (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((z * 96 ) + 42 ) % ( 475 ) ) + 26 )) ”
).

Definition wins_safety_wit_13_split_goal_1 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> (((z * 96 ) + 42 ) % ( 475 ) ))
|--
  “ (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <= INT_MAX) ”
.

Definition wins_safety_wit_13_split_goal_2 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> (((z * 96 ) + 42 ) % ( 475 ) ))
|--
  “ ((INT_MIN) <= ((((z * 96 ) + 42 ) % ( 475 ) ) + 26 )) ”
.

Definition wins_safety_wit_14 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i < 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> (((z * 96 ) + 42 ) % ( 475 ) ))
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition wins_safety_wit_15 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) = place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> (((z * 96 ) + 42 ) % ( 475 ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wins_safety_wit_16 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <> place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> (((z * 96 ) + 42 ) % ( 475 ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition wins_safety_wit_17 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <> place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "z" ) )) # Int  |-> (((z * 96 ) + 42 ) % ( 475 ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wins_safety_wit_18 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i >= 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  ((( &( "place" ) )) # Int  |-> place)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition wins_entail_wit_1 :=
(
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  TT && emp 
|--
  “ (26 <= place) ”
  &&  “ (place <= 500) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 25) ”
  &&  “ (0 <= ((score ÷ 50 ) % ( 475 ) )) ”
  &&  “ (((score ÷ 50 ) % ( 475 ) ) < 475) ”
  &&  “ (ShirtScanState score place 0 ((score ÷ 50 ) % ( 475 ) ) ) ”
  &&  emp
) \/
(
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  TT && emp 
|--
  “ (ShirtScanState score place 0 ((score ÷ 50 ) % ( 475 ) ) ) ”
  &&  “ (((score ÷ 50 ) % ( 475 ) ) < 475) ”
  &&  “ (0 <= ((score ÷ 50 ) % ( 475 ) )) ”
  &&  emp
).

Definition wins_entail_wit_1_split_goal_1 :=
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  (ShirtScanState score place 0 ((score ÷ 50 ) % ( 475 ) ) )
.

Definition wins_entail_wit_1_split_goal_2 :=
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  (((score ÷ 50 ) % ( 475 ) ) < 475)
.

Definition wins_entail_wit_1_split_goal_3 :=
forall (place: Z) (score: Z)  (PreH1 : (26 <= place)) (PreH2 : (place <= 500)) (PreH3 : (0 <= score)) (PreH4 : (score <= INT_MAX)),
  (0 <= ((score ÷ 50 ) % ( 475 ) ))
.

Definition wins_entail_wit_2 :=
(
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <> place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  TT && emp 
|--
  “ (26 <= place) ”
  &&  “ (place <= 500) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 25) ”
  &&  “ (0 <= (((z * 96 ) + 42 ) % ( 475 ) )) ”
  &&  “ ((((z * 96 ) + 42 ) % ( 475 ) ) < 475) ”
  &&  “ (ShirtScanState score place (i + 1 ) (((z * 96 ) + 42 ) % ( 475 ) ) ) ”
  &&  emp
) \/
(
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <> place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  TT && emp 
|--
  “ (ShirtScanState score place (i + 1 ) (((z * 96 ) + 42 ) % ( 475 ) ) ) ”
  &&  “ ((((z * 96 ) + 42 ) % ( 475 ) ) < 475) ”
  &&  “ (0 <= (((z * 96 ) + 42 ) % ( 475 ) )) ”
  &&  emp
).

Definition wins_entail_wit_2_split_goal_1 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <> place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  (ShirtScanState score place (i + 1 ) (((z * 96 ) + 42 ) % ( 475 ) ) )
.

Definition wins_entail_wit_2_split_goal_2 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <> place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  ((((z * 96 ) + 42 ) % ( 475 ) ) < 475)
.

Definition wins_entail_wit_2_split_goal_3 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) <> place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  (0 <= (((z * 96 ) + 42 ) % ( 475 ) ))
.

Definition wins_return_wit_1 :=
(
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i >= 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ (NoShirtSelection score place ) ”
  &&  emp
) \/
(
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i >= 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  TT && emp 
|--
  “ (NoShirtSelection score place ) ”
  &&  emp
).

Definition wins_return_wit_1_split_goal_1 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (i >= 25)) (PreH2 : (26 <= place)) (PreH3 : (place <= 500)) (PreH4 : (0 <= score)) (PreH5 : (score <= INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= 25)) (PreH8 : (0 <= z)) (PreH9 : (z < 475)) (PreH10 : (ShirtScanState score place i z )),
  (NoShirtSelection score place )
.

Definition wins_return_wit_2 :=
(
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) = place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (ShirtSelection score place ) ”
  &&  emp
) \/
(
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) = place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  TT && emp 
|--
  “ (ShirtSelection score ((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) ) ”
  &&  emp
).

Definition wins_return_wit_2_split_goal_1 :=
forall (place: Z) (score: Z) (i: Z) (z: Z)  (PreH1 : (((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) = place)) (PreH2 : (i < 25)) (PreH3 : (26 <= place)) (PreH4 : (place <= 500)) (PreH5 : (0 <= score)) (PreH6 : (score <= INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= 25)) (PreH9 : (0 <= z)) (PreH10 : (z < 475)) (PreH11 : (ShirtScanState score place i z )),
  (ShirtSelection score ((((z * 96 ) + 42 ) % ( 475 ) ) + 26 ) )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (0 <= (score - y ))) (PreH8 : ((score - y ) <= 49)) (PreH9 : (AlignmentSearch x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (((score - x ) <> (INT_MIN)) \/ (50 <> (-1))) ”
  &&  “ (50 <> 0) ”
.

Definition solver_safety_wit_2 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (0 <= (score - y ))) (PreH8 : ((score - y ) <= 49)) (PreH9 : (AlignmentSearch x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((score - x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (score - x )) ”
.

Definition solver_safety_wit_3 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (0 <= (score - y ))) (PreH8 : ((score - y ) <= 49)) (PreH9 : (AlignmentSearch x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (50 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 50) ”
.

Definition solver_safety_wit_4 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (0 <= (score - y ))) (PreH8 : ((score - y ) <= 49)) (PreH9 : (AlignmentSearch x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (((score - x ) % ( 50 ) ) <> 0)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y )) (PreH8 : (0 <= (score - y ))) (PreH9 : ((score - y ) <= 49)) (PreH10 : (AlignmentSearch x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((score + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (score + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (((score - x ) % ( 50 ) ) <> 0)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y )) (PreH8 : (0 <= (score - y ))) (PreH9 : ((score - y ) <= 49)) (PreH10 : (AlignmentSearch x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (p: Z) (x: Z) (y: Z) (score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 1)) (PreH3 : (ShirtSelection score p )) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y )) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475 ) ))) (PreH12 : (CandidateSearch p x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ False ”
.

Definition solver_safety_wit_8 :=
forall (p: Z) (x: Z) (y: Z) (score: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (NoShirtSelection score p )) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y )) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475 ) ))) (PreH12 : (CandidateSearch p x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ False ”
.

Definition solver_safety_wit_9 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475 ) ))) (PreH9 : (score <= (INT_MAX - 50 ))) (PreH10 : (CandidateSearch p x y score )) (PreH11 : (NoShirtSelection score p )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((score + 50 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (score + 50 )) ”
.

Definition solver_safety_wit_10 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475 ) ))) (PreH9 : (score <= (INT_MAX - 50 ))) (PreH10 : (CandidateSearch p x y score )) (PreH11 : (NoShirtSelection score p )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (50 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 50) ”
.

Definition solver_safety_wit_11 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score <= x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((((score - x ) + 99 ) <> (INT_MIN)) \/ (100 <> (-1))) ”
  &&  “ (100 <> 0) ”
.

Definition solver_safety_wit_13 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (((score - x ) + 99 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((score - x ) + 99 )) ”
.

Definition solver_safety_wit_14 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((score - x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (score - x )) ”
.

Definition solver_safety_wit_15 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (99 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 99) ”
.

Definition solver_safety_wit_16 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition solver_entail_wit_1 :=
(
forall (p: Z) (x: Z) (y: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )),
  TT && emp 
|--
  “ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= x) ”
  &&  “ (x <= 20000) ”
  &&  “ (Pre p x y ) ”
  &&  “ (0 <= (y - y )) ”
  &&  “ ((y - y ) <= 49) ”
  &&  “ (AlignmentSearch x y y ) ”
  &&  emp
) \/
(
forall (p: Z) (x: Z) (y: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )),
  TT && emp 
|--
  “ (AlignmentSearch x y y ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (p: Z) (x: Z) (y: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )),
  (AlignmentSearch x y y )
.

Definition solver_entail_wit_2 :=
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (((score - x ) % ( 50 ) ) <> 0)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y )) (PreH8 : (0 <= (score - y ))) (PreH9 : ((score - y ) <= 49)) (PreH10 : (AlignmentSearch x y score )),
  TT && emp 
|--
  “ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= x) ”
  &&  “ (x <= 20000) ”
  &&  “ (Pre p x y ) ”
  &&  “ (0 <= ((score + 1 ) - y )) ”
  &&  “ (((score + 1 ) - y ) <= 49) ”
  &&  “ (AlignmentSearch x y (score + 1 ) ) ”
  &&  emp
) \/
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (((score - x ) % ( 50 ) ) <> 0)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y )) (PreH8 : (0 <= (score - y ))) (PreH9 : ((score - y ) <= 49)) (PreH10 : (AlignmentSearch x y score )),
  TT && emp 
|--
  “ (AlignmentSearch x y (score + 1 ) ) ”
  &&  “ (((score + 1 ) - y ) <= 49) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (((score - x ) % ( 50 ) ) <> 0)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y )) (PreH8 : (0 <= (score - y ))) (PreH9 : ((score - y ) <= 49)) (PreH10 : (AlignmentSearch x y score )),
  (AlignmentSearch x y (score + 1 ) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (((score - x ) % ( 50 ) ) <> 0)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y )) (PreH8 : (0 <= (score - y ))) (PreH9 : ((score - y ) <= 49)) (PreH10 : (AlignmentSearch x y score )),
  (((score + 1 ) - y ) <= 49)
.

Definition solver_entail_wit_3 :=
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (((score - x ) % ( 50 ) ) = 0)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y )) (PreH8 : (0 <= (score - y ))) (PreH9 : ((score - y ) <= 49)) (PreH10 : (AlignmentSearch x y score )),
  TT && emp 
|--
  “ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= x) ”
  &&  “ (x <= 20000) ”
  &&  “ (Pre p x y ) ”
  &&  “ (y <= score) ”
  &&  “ (score <= (x + (50 * 475 ) )) ”
  &&  “ (CandidateSearch p x y score ) ”
  &&  emp
) \/
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (((score - x ) % ( 50 ) ) = 0)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y )) (PreH8 : (0 <= (score - y ))) (PreH9 : ((score - y ) <= 49)) (PreH10 : (AlignmentSearch x y score )),
  TT && emp 
|--
  “ (CandidateSearch p x y score ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (((score - x ) % ( 50 ) ) = 0)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (Pre p x y )) (PreH8 : (0 <= (score - y ))) (PreH9 : ((score - y ) <= 49)) (PreH10 : (AlignmentSearch x y score )),
  (CandidateSearch p x y score )
.

Definition solver_entail_wit_4 :=
(
forall (p: Z) (x: Z) (y: Z) (score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (NoShirtSelection score p )) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y )) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475 ) ))) (PreH12 : (CandidateSearch p x y score )),
  TT && emp 
|--
  “ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= x) ”
  &&  “ (x <= 20000) ”
  &&  “ (Pre p x y ) ”
  &&  “ (y <= score) ”
  &&  “ (score < (x + (50 * 475 ) )) ”
  &&  “ (score <= (INT_MAX - 50 )) ”
  &&  “ (CandidateSearch p x y score ) ”
  &&  “ (NoShirtSelection score p ) ”
  &&  emp
) \/
(
forall (p: Z) (x: Z) (y: Z) (score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (NoShirtSelection score p )) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y )) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475 ) ))) (PreH12 : (CandidateSearch p x y score )),
  TT && emp 
|--
  “ (score < (x + (50 * 475 ) )) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (p: Z) (x: Z) (y: Z) (score: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (NoShirtSelection score p )) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y )) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475 ) ))) (PreH12 : (CandidateSearch p x y score )),
  (score < (x + (50 * 475 ) ))
.

Definition solver_entail_wit_5 :=
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475 ) ))) (PreH9 : (score <= (INT_MAX - 50 ))) (PreH10 : (CandidateSearch p x y score )) (PreH11 : (NoShirtSelection score p )),
  TT && emp 
|--
  “ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= x) ”
  &&  “ (x <= 20000) ”
  &&  “ (Pre p x y ) ”
  &&  “ (y <= (score + 50 )) ”
  &&  “ ((score + 50 ) <= (x + (50 * 475 ) )) ”
  &&  “ (CandidateSearch p x y (score + 50 ) ) ”
  &&  emp
) \/
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475 ) ))) (PreH9 : (score <= (INT_MAX - 50 ))) (PreH10 : (CandidateSearch p x y score )) (PreH11 : (NoShirtSelection score p )),
  TT && emp 
|--
  “ (CandidateSearch p x y (score + 50 ) ) ”
  &&  “ ((score + 50 ) <= (x + (50 * 475 ) )) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475 ) ))) (PreH9 : (score <= (INT_MAX - 50 ))) (PreH10 : (CandidateSearch p x y score )) (PreH11 : (NoShirtSelection score p )),
  (CandidateSearch p x y (score + 50 ) )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (y <= score)) (PreH8 : (score < (x + (50 * 475 ) ))) (PreH9 : (score <= (INT_MAX - 50 ))) (PreH10 : (CandidateSearch p x y score )) (PreH11 : (NoShirtSelection score p )),
  ((score + 50 ) <= (x + (50 * 475 ) ))
.

Definition solver_entail_wit_6 :=
(
forall (p: Z) (x: Z) (y: Z) (score: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (ShirtSelection score p )) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y )) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475 ) ))) (PreH12 : (CandidateSearch p x y score )),
  TT && emp 
|--
  “ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= x) ”
  &&  “ (x <= 20000) ”
  &&  “ (y <= score) ”
  &&  “ (score <= (x + (50 * 475 ) )) ”
  &&  “ (FirstWinningCandidate p x y score ) ”
  &&  emp
) \/
(
forall (p: Z) (x: Z) (y: Z) (score: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (ShirtSelection score p )) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y )) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475 ) ))) (PreH12 : (CandidateSearch p x y score )),
  TT && emp 
|--
  “ (FirstWinningCandidate p x y score ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (p: Z) (x: Z) (y: Z) (score: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 1)) (PreH3 : (ShirtSelection score p )) (PreH4 : (26 <= p)) (PreH5 : (p <= 500)) (PreH6 : (1 <= y)) (PreH7 : (y <= x)) (PreH8 : (x <= 20000)) (PreH9 : (Pre p x y )) (PreH10 : (y <= score)) (PreH11 : (score <= (x + (50 * 475 ) ))) (PreH12 : (CandidateSearch p x y score )),
  (FirstWinningCandidate p x y score )
.

Definition solver_return_wit_1 :=
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score <= x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  TT && emp 
|--
  “ (Spec p x y 0 ) ”
  &&  emp
) \/
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score <= x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  TT && emp 
|--
  “ (Spec p x y 0 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score <= x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  (Spec p x y 0 )
.

Definition solver_return_wit_2 :=
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  TT && emp 
|--
  “ (Spec p x y (((score - x ) + 99 ) ÷ 100 ) ) ”
  &&  emp
) \/
(
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  TT && emp 
|--
  “ (Spec p x y (((score - x ) + 99 ) ÷ 100 ) ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (score > x)) (PreH2 : (26 <= p)) (PreH3 : (p <= 500)) (PreH4 : (1 <= y)) (PreH5 : (y <= x)) (PreH6 : (x <= 20000)) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (FirstWinningCandidate p x y score )),
  (Spec p x y (((score - x ) + 99 ) ÷ 100 ) )
.

Definition solver_partial_solve_wit_1 :=
forall (p: Z) (x: Z) (y: Z) (score: Z)  (PreH1 : (26 <= p)) (PreH2 : (p <= 500)) (PreH3 : (1 <= y)) (PreH4 : (y <= x)) (PreH5 : (x <= 20000)) (PreH6 : (Pre p x y )) (PreH7 : (y <= score)) (PreH8 : (score <= (x + (50 * 475 ) ))) (PreH9 : (CandidateSearch p x y score )),
  TT && emp 
|--
  “ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= INT_MAX) ”
  &&  “ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= x) ”
  &&  “ (x <= 20000) ”
  &&  “ (Pre p x y ) ”
  &&  “ (y <= score) ”
  &&  “ (score <= (x + (50 * 475 ) )) ”
  &&  “ (CandidateSearch p x y score ) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_wins_safety_wit_1 : wins_safety_wit_1.
Axiom proof_of_wins_safety_wit_2 : wins_safety_wit_2.
Axiom proof_of_wins_safety_wit_3 : wins_safety_wit_3.
Axiom proof_of_wins_safety_wit_4 : wins_safety_wit_4.
Axiom proof_of_wins_safety_wit_5 : wins_safety_wit_5.
Axiom proof_of_wins_safety_wit_6 : wins_safety_wit_6.
Axiom proof_of_wins_safety_wit_7 : wins_safety_wit_7.
Axiom proof_of_wins_safety_wit_8 : wins_safety_wit_8.
Axiom proof_of_wins_safety_wit_9 : wins_safety_wit_9.
Axiom proof_of_wins_safety_wit_10 : wins_safety_wit_10.
Axiom proof_of_wins_safety_wit_11 : wins_safety_wit_11.
Axiom proof_of_wins_safety_wit_12 : wins_safety_wit_12.
Axiom proof_of_wins_safety_wit_13 : wins_safety_wit_13.
Axiom proof_of_wins_safety_wit_14 : wins_safety_wit_14.
Axiom proof_of_wins_safety_wit_15 : wins_safety_wit_15.
Axiom proof_of_wins_safety_wit_16 : wins_safety_wit_16.
Axiom proof_of_wins_safety_wit_17 : wins_safety_wit_17.
Axiom proof_of_wins_safety_wit_18 : wins_safety_wit_18.
Axiom proof_of_wins_entail_wit_1 : wins_entail_wit_1.
Axiom proof_of_wins_entail_wit_2 : wins_entail_wit_2.
Axiom proof_of_wins_return_wit_1 : wins_return_wit_1.
Axiom proof_of_wins_return_wit_2 : wins_return_wit_2.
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
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
