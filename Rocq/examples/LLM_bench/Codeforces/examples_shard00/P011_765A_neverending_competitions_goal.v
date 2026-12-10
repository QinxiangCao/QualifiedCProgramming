From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8.[16]; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited ((@list Z) * (@list Z))),
ALL (home_data: (@list Z)),
ALL (flights_data: (@list ((@list Z) * (@list Z)))),
ALL (flight_rows: (@list (@list (@option Z)))),
HoareFun ([ * i8;  * i8.[16]; i32], i32)%ctype
  (fun '((_ as home), ((_ as flights), (_ as n))) =>
  (“ (((@Zlength Z) (home_data)) = 3) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90))) ”
  &&  “ (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data))) ”
  &&  “ (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100) ”
  &&  “ (Pre home_data flights_data ) ”
  &&  “ (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data))) ”
  &&  “ (((@Zlength (@list (@option Z))) (flight_rows)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows )))
  (fun '((_ as home), ((_ as flights), (_ as n))) retval =>
(orp
  (EX (result: (@list Z)) ,
  “ (Spec home_data flights_data result ) ”
  &&  “ (retval = 1) ”
  &&  “ (result = ((@cons Z) (104) (((@cons Z) (111) (((@cons Z) (109) (((@cons Z) (101) ((@nil Z)))))))))) ”
  &&  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows ))
  (EX (result_2: (@list Z)) ,
  “ (Spec home_data flights_data result_2 ) ”
  &&  “ (retval = 0) ”
  &&  “ (result_2 = ((@cons Z) (99) (((@cons Z) (111) (((@cons Z) (110) (((@cons Z) (116) (((@cons Z) (101) (((@cons Z) (115) (((@cons Z) (116) ((@nil Z)))))))))))))))) ”
  &&  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows ))))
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
forall (home_data: (@list Z)) (flights_data: (@list ((@list Z) * (@list Z)))) (flight_rows: (@list (@list (@option Z)))) (home: Z) (flights: Z) (n: Z)  `(Inhabited ((@list Z) * (@list Z))) (PreH1 : (((@Zlength Z) (home_data)) = 3)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90)))) (PreH3 : (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH4 : (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100)) (PreH5 : (Pre home_data flights_data )) (PreH6 : (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH7 : (((@Zlength (@list (@option Z))) (flight_rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "home" ) )) # Ptr  |-> home)
  **  ((( &( "flights" ) )) # Ptr  |-> flights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (home_data: (@list Z)) (flights_data: (@list ((@list Z) * (@list Z)))) (flight_rows: (@list (@list (@option Z)))) (home: Z) (flights: Z) (n: Z)  `(Inhabited ((@list Z) * (@list Z))) (PreH1 : (((@Zlength Z) (home_data)) = 3)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90)))) (PreH3 : (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH4 : (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100)) (PreH5 : (Pre home_data flights_data )) (PreH6 : (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH7 : (((@Zlength (@list (@option Z))) (flight_rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "home" ) )) # Ptr  |-> home)
  **  ((( &( "flights" ) )) # Ptr  |-> flights)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_return_wit_1 :=
(
forall (home_data: (@list Z)) (flights_data: (@list ((@list Z) * (@list Z)))) (flight_rows: (@list (@list (@option Z)))) (home: Z) (flights: Z) (n: Z)  `(Inhabited ((@list Z) * (@list Z))) (PreH1 : ((Z.land n 1) <> 0)) (PreH2 : (((@Zlength Z) (home_data)) = 3)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90)))) (PreH4 : (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH5 : (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data )) (PreH7 : (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH8 : (((@Zlength (@list (@option Z))) (flight_rows)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows )
|--
  EX (result: (@list Z)) ,
  “ (Spec home_data flights_data result ) ”
  &&  “ (0 = 0) ”
  &&  “ (result = ((@cons Z) (99) (((@cons Z) (111) (((@cons Z) (110) (((@cons Z) (116) (((@cons Z) (101) (((@cons Z) (115) (((@cons Z) (116) ((@nil Z)))))))))))))))) ”
  &&  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows )
) \/
(
forall (home_data: (@list Z)) (flights_data: (@list ((@list Z) * (@list Z)))) (flight_rows: (@list (@list (@option Z)))) (n: Z)  `(Inhabited ((@list Z) * (@list Z))) (PreH1 : ((Z.land n 1) <> 0)) (PreH2 : (((@Zlength Z) (home_data)) = 3)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90)))) (PreH4 : (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH5 : (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data )) (PreH7 : (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH8 : (((@Zlength (@list (@option Z))) (flight_rows)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  TT && emp 
|--
  “ (Spec home_data flights_data ((@cons Z) (99) (((@cons Z) (111) (((@cons Z) (110) (((@cons Z) (116) (((@cons Z) (101) (((@cons Z) (115) (((@cons Z) (116) ((@nil Z))))))))))))))) ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (home_data: (@list Z)) (flights_data: (@list ((@list Z) * (@list Z)))) (flight_rows: (@list (@list (@option Z)))) (n: Z)  `(Inhabited ((@list Z) * (@list Z))) (PreH1 : ((Z.land n 1) <> 0)) (PreH2 : (((@Zlength Z) (home_data)) = 3)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90)))) (PreH4 : (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH5 : (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data )) (PreH7 : (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH8 : (((@Zlength (@list (@option Z))) (flight_rows)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (Spec home_data flights_data ((@cons Z) (99) (((@cons Z) (111) (((@cons Z) (110) (((@cons Z) (116) (((@cons Z) (101) (((@cons Z) (115) (((@cons Z) (116) ((@nil Z))))))))))))))) )
.

Definition solver_return_wit_2 :=
(
forall (home_data: (@list Z)) (flights_data: (@list ((@list Z) * (@list Z)))) (flight_rows: (@list (@list (@option Z)))) (home: Z) (flights: Z) (n: Z)  `(Inhabited ((@list Z) * (@list Z))) (PreH1 : ((Z.land n 1) = 0)) (PreH2 : (((@Zlength Z) (home_data)) = 3)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90)))) (PreH4 : (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH5 : (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data )) (PreH7 : (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH8 : (((@Zlength (@list (@option Z))) (flight_rows)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows )
|--
  EX (result: (@list Z)) ,
  “ (Spec home_data flights_data result ) ”
  &&  “ (1 = 1) ”
  &&  “ (result = ((@cons Z) (104) (((@cons Z) (111) (((@cons Z) (109) (((@cons Z) (101) ((@nil Z)))))))))) ”
  &&  (store_string home home_data )
  **  (CharArray2.mixed_full flights n 16 flight_rows )
) \/
(
forall (home_data: (@list Z)) (flights_data: (@list ((@list Z) * (@list Z)))) (flight_rows: (@list (@list (@option Z)))) (n: Z)  `(Inhabited ((@list Z) * (@list Z))) (PreH1 : ((Z.land n 1) = 0)) (PreH2 : (((@Zlength Z) (home_data)) = 3)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90)))) (PreH4 : (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH5 : (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data )) (PreH7 : (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH8 : (((@Zlength (@list (@option Z))) (flight_rows)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  TT && emp 
|--
  “ (Spec home_data flights_data ((@cons Z) (104) (((@cons Z) (111) (((@cons Z) (109) (((@cons Z) (101) ((@nil Z))))))))) ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (home_data: (@list Z)) (flights_data: (@list ((@list Z) * (@list Z)))) (flight_rows: (@list (@list (@option Z)))) (n: Z)  `(Inhabited ((@list Z) * (@list Z))) (PreH1 : ((Z.land n 1) = 0)) (PreH2 : (((@Zlength Z) (home_data)) = 3)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((65 <= (Znth j home_data 0)) /\ ((Znth j home_data 0) <= 90)))) (PreH4 : (1 <= ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH5 : (((@Zlength ((@list Z) * (@list Z))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data )) (PreH7 : (n = ((@Zlength ((@list Z) * (@list Z))) (flights_data)))) (PreH8 : (((@Zlength (@list (@option Z))) (flight_rows)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((((((@Zlength Z) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3) /\ (((@Zlength Z) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant))))) = 3)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < 3)) -> ((((((65 <= ((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0))) /\ (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (65 <= ((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))) /\ (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)) <= 90)) /\ (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@fst (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))) /\ (((@Znth (@option Z)) ((5 + j )) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@snd (@list Z) (@list Z)) ((Znth i flights_data inhabitant)))) (0)))))))) /\ (((@Znth (@option Z)) (3) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (45)))) /\ (((@Znth (@option Z)) (4) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (62)))) /\ (((@Znth (@option Z)) (8) (((@Znth (@list (@option Z))) (i) (flight_rows) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (Spec home_data flights_data ((@cons Z) (104) (((@cons Z) (111) (((@cons Z) (109) (((@cons Z) (101) ((@nil Z))))))))) )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.

End VC_Correct.
