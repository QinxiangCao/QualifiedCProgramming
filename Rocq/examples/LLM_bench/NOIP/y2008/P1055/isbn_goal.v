From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1055 Require Import isbn_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1055 Require Import isbn_c_program_spec.
Import isbn_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1055.isbn_lib.
Local Open Scope sac_scope.

(*----- Function isbn_correct -----*)

Definition isbn_correct_safety_wit_1 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_1_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_1_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_2 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((9 * ((Znth 10 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (9 * ((Znth 10 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((9 * ((Znth 10 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (9 * ((Znth 10 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_2_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((9 * ((Znth 10 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_2_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (9 * ((Znth 10 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_3 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 10 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 10 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 10 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 10 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_3_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 10 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_3_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 10 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_4 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_4_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_4_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_5 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((8 * ((Znth 9 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 * ((Znth 9 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((8 * ((Znth 9 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 * ((Znth 9 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_5_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((8 * ((Znth 9 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_5_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (8 * ((Znth 9 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_6 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 9 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 9 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 9 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 9 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_6_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 9 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_6_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 9 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_7 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_7_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_7_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_8 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((7 * ((Znth 8 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (7 * ((Znth 8 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((7 * ((Znth 8 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (7 * ((Znth 8 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_8_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((7 * ((Znth 8 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_8_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (7 * ((Znth 8 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_9 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 8 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 8 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 8 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 8 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_9_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 8 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_9_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 8 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_10 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_10_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_10_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_11 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((6 * ((Znth 7 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 * ((Znth 7 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((6 * ((Znth 7 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 * ((Znth 7 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_11_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((6 * ((Znth 7 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_11_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (6 * ((Znth 7 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_12 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 7 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 7 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 7 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 7 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_12_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 7 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_12_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 7 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_13 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_13_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_13_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_14 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((5 * ((Znth 6 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (5 * ((Znth 6 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((5 * ((Znth 6 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (5 * ((Znth 6 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_14_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((5 * ((Znth 6 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_14_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (5 * ((Znth 6 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_15 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 6 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 6 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 6 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 6 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_15_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 6 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_15_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 6 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_16 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_16_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_16_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_17 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((4 * ((Znth 4 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * ((Znth 4 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((4 * ((Znth 4 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * ((Znth 4 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_17_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((4 * ((Znth 4 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_17_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (4 * ((Znth 4 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_18 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 4 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 4 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 4 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 4 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_18_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 4 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_18_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 4 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_19 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_19_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_19_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_20 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((3 * ((Znth 3 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * ((Znth 3 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((3 * ((Znth 3 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * ((Znth 3 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_20_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((3 * ((Znth 3 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_20_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (3 * ((Znth 3 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_21 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 3 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 3 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 3 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 3 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_21_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 3 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_21_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 3 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_22 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_22_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_22_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_23 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((2 * ((Znth 2 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * ((Znth 2 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((2 * ((Znth 2 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * ((Znth 2 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_23_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((2 * ((Znth 2 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_23_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (2 * ((Znth 2 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_24 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 2 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 2 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 2 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 2 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_24_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 2 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_24_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 2 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_25 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 0 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 0 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_25_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 0 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_25_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 0 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_26 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s 14 l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition isbn_correct_safety_wit_27 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_28 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition isbn_correct_safety_wit_29 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition isbn_correct_safety_wit_30 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_31 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition isbn_correct_safety_wit_32 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition isbn_correct_safety_wit_33 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_34 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition isbn_correct_safety_wit_35 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition isbn_correct_safety_wit_36 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_37 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition isbn_correct_safety_wit_38 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition isbn_correct_safety_wit_39 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_40 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition isbn_correct_safety_wit_41 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition isbn_correct_safety_wit_42 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_43 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition isbn_correct_safety_wit_44 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition isbn_correct_safety_wit_45 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_46 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition isbn_correct_safety_wit_47 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition isbn_correct_safety_wit_48 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_49 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition isbn_correct_safety_wit_50 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition isbn_correct_safety_wit_51 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_52 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_52_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_52_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_53 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((9 * ((Znth 10 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (9 * ((Znth 10 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((9 * ((Znth 10 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (9 * ((Znth 10 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_53_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((9 * ((Znth 10 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_53_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (9 * ((Znth 10 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_54 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 10 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 10 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 10 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 10 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_54_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 10 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_54_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 10 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_55 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_55_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_55_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_56 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((8 * ((Znth 9 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 * ((Znth 9 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((8 * ((Znth 9 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (8 * ((Znth 9 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_56_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((8 * ((Znth 9 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_56_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (8 * ((Znth 9 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_57 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 9 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 9 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 9 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 9 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_57_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 9 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_57_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 9 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_58 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_58_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_58_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_59 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((7 * ((Znth 8 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (7 * ((Znth 8 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((7 * ((Znth 8 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (7 * ((Znth 8 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_59_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((7 * ((Znth 8 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_59_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (7 * ((Znth 8 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_60 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 8 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 8 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 8 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 8 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_60_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 8 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_60_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 8 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_61 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_61_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_61_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_62 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((6 * ((Znth 7 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 * ((Znth 7 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((6 * ((Znth 7 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (6 * ((Znth 7 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_62_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((6 * ((Znth 7 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_62_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (6 * ((Znth 7 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_63 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 7 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 7 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 7 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 7 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_63_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 7 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_63_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 7 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_64 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_64_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_64_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_65 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((5 * ((Znth 6 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (5 * ((Znth 6 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((5 * ((Znth 6 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (5 * ((Znth 6 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_65_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((5 * ((Znth 6 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_65_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (5 * ((Znth 6 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_66 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 6 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 6 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 6 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 6 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_66_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 6 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_66_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 6 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_67 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_67_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_67_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_68 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((4 * ((Znth 4 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * ((Znth 4 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((4 * ((Znth 4 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * ((Znth 4 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_68_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((4 * ((Znth 4 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_68_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (4 * ((Znth 4 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_69 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 4 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 4 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 4 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 4 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_69_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 4 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_69_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 4 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_70 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_70_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_70_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_71 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((3 * ((Znth 3 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * ((Znth 3 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((3 * ((Znth 3 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * ((Znth 3 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_71_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((3 * ((Znth 3 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_71_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (3 * ((Znth 3 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_72 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 3 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 3 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 3 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 3 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_72_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 3 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_72_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 3 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_73 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) )) ”
).

Definition isbn_correct_safety_wit_73_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_73_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) )) ”
.

Definition isbn_correct_safety_wit_74 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((2 * ((Znth 2 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * ((Znth 2 l 0) - 48 ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((2 * ((Znth 2 l 0) - 48 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * ((Znth 2 l 0) - 48 ) )) ”
).

Definition isbn_correct_safety_wit_74_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((2 * ((Znth 2 l 0) - 48 ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_74_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (2 * ((Znth 2 l 0) - 48 ) )) ”
.

Definition isbn_correct_safety_wit_75 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 2 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 2 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 2 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 2 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_75_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 2 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_75_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 2 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_76 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 0 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 l 0) - 48 )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 0 l 0) - 48 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth 0 l 0) - 48 )) ”
).

Definition isbn_correct_safety_wit_76_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth 0 l 0) - 48 ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_76_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= ((Znth 0 l 0) - 48 )) ”
.

Definition isbn_correct_safety_wit_77 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s 14 l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition isbn_correct_safety_wit_78 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_79 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition isbn_correct_safety_wit_80 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition isbn_correct_safety_wit_81 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_82 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition isbn_correct_safety_wit_83 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition isbn_correct_safety_wit_84 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_85 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition isbn_correct_safety_wit_86 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition isbn_correct_safety_wit_87 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_88 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition isbn_correct_safety_wit_89 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition isbn_correct_safety_wit_90 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_91 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition isbn_correct_safety_wit_92 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition isbn_correct_safety_wit_93 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_94 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition isbn_correct_safety_wit_95 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition isbn_correct_safety_wit_96 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_97 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (8 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 8) ”
.

Definition isbn_correct_safety_wit_98 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition isbn_correct_safety_wit_99 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_100 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (9 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 9) ”
.

Definition isbn_correct_safety_wit_101 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition isbn_correct_safety_wit_102 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_103 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "check" ) )) # Int  |->_)
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) <> (INT_MIN)) \/ (11 <> (-1))) ”
  &&  “ (11 <> 0) ”
.

Definition isbn_correct_safety_wit_104 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "check" ) )) # Int  |->_)
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (11 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 11) ”
.

Definition isbn_correct_safety_wit_105 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "check" ) )) # Int  |->_)
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) <> (INT_MIN)) \/ (11 <> (-1))) ”
  &&  “ (11 <> 0) ”
.

Definition isbn_correct_safety_wit_106 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "check" ) )) # Int  |->_)
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (11 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 11) ”
.

Definition isbn_correct_safety_wit_107 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition isbn_correct_safety_wit_108 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition isbn_correct_safety_wit_109 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (88 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 88) ”
.

Definition isbn_correct_safety_wit_110 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (88 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 88) ”
.

Definition isbn_correct_safety_wit_111 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
).

Definition isbn_correct_safety_wit_111_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_111_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
.

Definition isbn_correct_safety_wit_112 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_113 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
) \/
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
).

Definition isbn_correct_safety_wit_113_split_goal_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ) <= INT_MAX) ”
.

Definition isbn_correct_safety_wit_113_split_goal_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((INT_MIN) <= (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
.

Definition isbn_correct_safety_wit_114 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "code" ) )) # Int  |->_)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition isbn_correct_safety_wit_115 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition isbn_correct_safety_wit_116 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition isbn_correct_safety_wit_117 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition isbn_correct_safety_wit_118 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  (CharArray.full s 14 l )
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition isbn_correct_safety_wit_119 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ False ”
.

Definition isbn_correct_safety_wit_120 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ False ”
.

Definition isbn_correct_safety_wit_121 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition isbn_correct_safety_wit_122 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition isbn_correct_safety_wit_123 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition isbn_correct_safety_wit_124 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (82 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 82) ”
.

Definition isbn_correct_safety_wit_125 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (82 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 82) ”
.

Definition isbn_correct_safety_wit_126 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (82 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 82) ”
.

Definition isbn_correct_safety_wit_127 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (0) (82) (l)) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition isbn_correct_safety_wit_128 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (0) (82) (l)) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition isbn_correct_safety_wit_129 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (0) (82) (l)) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition isbn_correct_safety_wit_130 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (0) (82) (l)) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (105 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 105) ”
.

Definition isbn_correct_safety_wit_131 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (0) (82) (l)) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (105 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 105) ”
.

Definition isbn_correct_safety_wit_132 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (0) (82) (l)) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (105 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 105) ”
.

Definition isbn_correct_safety_wit_133 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition isbn_correct_safety_wit_134 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition isbn_correct_safety_wit_135 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition isbn_correct_safety_wit_136 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (103 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 103) ”
.

Definition isbn_correct_safety_wit_137 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (103 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 103) ”
.

Definition isbn_correct_safety_wit_138 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (103 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 103) ”
.

Definition isbn_correct_safety_wit_139 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition isbn_correct_safety_wit_140 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition isbn_correct_safety_wit_141 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition isbn_correct_safety_wit_142 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (104 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 104) ”
.

Definition isbn_correct_safety_wit_143 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (104 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 104) ”
.

Definition isbn_correct_safety_wit_144 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (104 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 104) ”
.

Definition isbn_correct_safety_wit_145 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition isbn_correct_safety_wit_146 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition isbn_correct_safety_wit_147 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition isbn_correct_safety_wit_148 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (116 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 116) ”
.

Definition isbn_correct_safety_wit_149 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (116 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 116) ”
.

Definition isbn_correct_safety_wit_150 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (116 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 116) ”
.

Definition isbn_correct_safety_wit_151 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition isbn_correct_safety_wit_152 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition isbn_correct_safety_wit_153 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition isbn_correct_safety_wit_154 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition isbn_correct_safety_wit_155 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition isbn_correct_safety_wit_156 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition isbn_correct_safety_wit_157 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> 88)
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition isbn_correct_safety_wit_158 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition isbn_correct_safety_wit_159 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
  **  ((( &( "code" ) )) # Int  |-> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))
  **  ((( &( "check" ) )) # Int  |-> (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ))
  **  ((( &( "sum" ) )) # Int  |-> ((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (12 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 12) ”
.

Definition isbn_correct_return_wit_1 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (12) (88) (l)) )
|--
  EX (out: (@list Z)) ,
  “ (s = s) ”
  &&  “ (ISBNResult l out ) ”
  &&  (CharArray.full s 14 out )
) \/
(
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) <> 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  TT && emp 
|--
  “ (ISBNResult l ((@replace_Znth Z) (12) (88) (l)) ) ”
  &&  emp
).

Definition isbn_correct_return_wit_1_split_goal_1 :=
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) <> 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (ISBNResult l ((@replace_Znth Z) (12) (88) (l)) )
.

Definition isbn_correct_return_wit_2 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (12) ((signed_last_nbits ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) (8))) (l)) )
|--
  EX (out: (@list Z)) ,
  “ (s = s) ”
  &&  “ (ISBNResult l out ) ”
  &&  (CharArray.full s 14 out )
) \/
(
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  TT && emp 
|--
  “ (ISBNResult l ((@replace_Znth Z) (12) ((signed_last_nbits ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) (8))) (l)) ) ”
  &&  emp
).

Definition isbn_correct_return_wit_2_split_goal_1 :=
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (ISBNResult l ((@replace_Znth Z) (12) ((signed_last_nbits ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) (8))) (l)) )
.

Definition isbn_correct_return_wit_3 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (12) ((signed_last_nbits ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) (8))) (l)) )
|--
  EX (out: (@list Z)) ,
  “ (s = s) ”
  &&  “ (ISBNResult l out ) ”
  &&  (CharArray.full s 14 out )
) \/
(
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  TT && emp 
|--
  “ (ISBNResult l ((@replace_Znth Z) (12) ((signed_last_nbits ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) (8))) (l)) ) ”
  &&  emp
).

Definition isbn_correct_return_wit_3_split_goal_1 :=
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (ISBNResult l ((@replace_Znth Z) (12) ((signed_last_nbits ((48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) (8))) (l)) )
.

Definition isbn_correct_return_wit_4 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))))) )
|--
  EX (out: (@list Z)) ,
  “ (s = s) ”
  &&  “ (ISBNResult l out ) ”
  &&  (CharArray.full s 14 out )
) \/
(
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  TT && emp 
|--
  “ (ISBNResult l ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))))) ) ”
  &&  emp
).

Definition isbn_correct_return_wit_4_split_goal_1 :=
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (ISBNResult l ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))))) )
.

Definition isbn_correct_return_wit_5 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))))) )
|--
  EX (out: (@list Z)) ,
  “ (s = s) ”
  &&  “ (ISBNResult l out ) ”
  &&  (CharArray.full s 14 out )
) \/
(
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  TT && emp 
|--
  “ (ISBNResult l ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))))) ) ”
  &&  emp
).

Definition isbn_correct_return_wit_5_split_goal_1 :=
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (ISBNResult l ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))))) )
.

Definition isbn_correct_return_wit_6 :=
(
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))))) )
|--
  EX (out: (@list Z)) ,
  “ (s = s) ”
  &&  “ (ISBNResult l out ) ”
  &&  (CharArray.full s 14 out )
) \/
(
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  TT && emp 
|--
  “ (ISBNResult l ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))))) ) ”
  &&  emp
).

Definition isbn_correct_return_wit_6_split_goal_1 :=
forall (l: (@list Z))  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (ISBNResult l ((@replace_Znth Z) (5) (0) (((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))))) )
.

Definition isbn_correct_partial_solve_wit_1 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (0 * sizeof(CHAR)))) # Char  |-> (Znth 0 l 0))
  **  (CharArray.missing_i s 0 0 14 l )
.

Definition isbn_correct_partial_solve_wit_2 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (2 * sizeof(CHAR)))) # Char  |-> (Znth 2 l 0))
  **  (CharArray.missing_i s 2 0 14 l )
.

Definition isbn_correct_partial_solve_wit_3 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (3 * sizeof(CHAR)))) # Char  |-> (Znth 3 l 0))
  **  (CharArray.missing_i s 3 0 14 l )
.

Definition isbn_correct_partial_solve_wit_4 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (4 * sizeof(CHAR)))) # Char  |-> (Znth 4 l 0))
  **  (CharArray.missing_i s 4 0 14 l )
.

Definition isbn_correct_partial_solve_wit_5 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (6 * sizeof(CHAR)))) # Char  |-> (Znth 6 l 0))
  **  (CharArray.missing_i s 6 0 14 l )
.

Definition isbn_correct_partial_solve_wit_6 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (7 * sizeof(CHAR)))) # Char  |-> (Znth 7 l 0))
  **  (CharArray.missing_i s 7 0 14 l )
.

Definition isbn_correct_partial_solve_wit_7 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (8 * sizeof(CHAR)))) # Char  |-> (Znth 8 l 0))
  **  (CharArray.missing_i s 8 0 14 l )
.

Definition isbn_correct_partial_solve_wit_8 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (9 * sizeof(CHAR)))) # Char  |-> (Znth 9 l 0))
  **  (CharArray.missing_i s 9 0 14 l )
.

Definition isbn_correct_partial_solve_wit_9 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH8 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (10 * sizeof(CHAR)))) # Char  |-> (Znth 10 l 0))
  **  (CharArray.missing_i s 10 0 14 l )
.

Definition isbn_correct_partial_solve_wit_10 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (0 * sizeof(CHAR)))) # Char  |-> (Znth 0 l 0))
  **  (CharArray.missing_i s 0 0 14 l )
.

Definition isbn_correct_partial_solve_wit_11 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (2 * sizeof(CHAR)))) # Char  |-> (Znth 2 l 0))
  **  (CharArray.missing_i s 2 0 14 l )
.

Definition isbn_correct_partial_solve_wit_12 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (3 * sizeof(CHAR)))) # Char  |-> (Znth 3 l 0))
  **  (CharArray.missing_i s 3 0 14 l )
.

Definition isbn_correct_partial_solve_wit_13 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (4 * sizeof(CHAR)))) # Char  |-> (Znth 4 l 0))
  **  (CharArray.missing_i s 4 0 14 l )
.

Definition isbn_correct_partial_solve_wit_14 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (6 * sizeof(CHAR)))) # Char  |-> (Znth 6 l 0))
  **  (CharArray.missing_i s 6 0 14 l )
.

Definition isbn_correct_partial_solve_wit_15 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (7 * sizeof(CHAR)))) # Char  |-> (Znth 7 l 0))
  **  (CharArray.missing_i s 7 0 14 l )
.

Definition isbn_correct_partial_solve_wit_16 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (8 * sizeof(CHAR)))) # Char  |-> (Znth 8 l 0))
  **  (CharArray.missing_i s 8 0 14 l )
.

Definition isbn_correct_partial_solve_wit_17 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (9 * sizeof(CHAR)))) # Char  |-> (Znth 9 l 0))
  **  (CharArray.missing_i s 9 0 14 l )
.

Definition isbn_correct_partial_solve_wit_18 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : (((@Zlength Z) (l)) = 14)) (PreH2 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH3 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH4 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH7 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (10 * sizeof(CHAR)))) # Char  |-> (Znth 10 l 0))
  **  (CharArray.missing_i s 10 0 14 l )
.

Definition isbn_correct_partial_solve_wit_19 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (12 * sizeof(CHAR)))) # Char  |-> (Znth 12 l 0))
  **  (CharArray.missing_i s 12 0 14 l )
.

Definition isbn_correct_partial_solve_wit_20 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (12 * sizeof(CHAR)))) # Char  |-> (Znth 12 l 0))
  **  (CharArray.missing_i s 12 0 14 l )
.

Definition isbn_correct_partial_solve_wit_21 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH9 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (12 * sizeof(CHAR)))) # Char  |-> (Znth 12 l 0))
  **  (CharArray.missing_i s 12 0 14 l )
.

Definition isbn_correct_partial_solve_wit_22 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH2 : (((@Zlength Z) (l)) = 14)) (PreH3 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH4 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH5 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH8 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (12 * sizeof(CHAR)))) # Char  |-> (Znth 12 l 0))
  **  (CharArray.missing_i s 12 0 14 l )
.

Definition isbn_correct_partial_solve_wit_23 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ ((Znth 12 l 0) = 88) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 0 0 14 l )
.

Definition isbn_correct_partial_solve_wit_24 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 0 0 14 l )
.

Definition isbn_correct_partial_solve_wit_25 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 0 0 14 l )
.

Definition isbn_correct_partial_solve_wit_26 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (0) (82) (l)) )
|--
  “ ((Znth 12 l 0) = 88) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 1 0 14 ((@replace_Znth Z) (0) (82) (l)) )
.

Definition isbn_correct_partial_solve_wit_27 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (0) (82) (l)) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 1 0 14 ((@replace_Znth Z) (0) (82) (l)) )
.

Definition isbn_correct_partial_solve_wit_28 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (0) (82) (l)) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 1 0 14 ((@replace_Znth Z) (0) (82) (l)) )
.

Definition isbn_correct_partial_solve_wit_29 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
|--
  “ ((Znth 12 l 0) = 88) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (2 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 2 0 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
.

Definition isbn_correct_partial_solve_wit_30 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (2 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 2 0 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
.

Definition isbn_correct_partial_solve_wit_31 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (2 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 2 0 14 ((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))) )
.

Definition isbn_correct_partial_solve_wit_32 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
|--
  “ ((Znth 12 l 0) = 88) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (3 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 3 0 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
.

Definition isbn_correct_partial_solve_wit_33 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (3 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 3 0 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
.

Definition isbn_correct_partial_solve_wit_34 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (3 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 3 0 14 ((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))) )
.

Definition isbn_correct_partial_solve_wit_35 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
|--
  “ ((Znth 12 l 0) = 88) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (4 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 4 0 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
.

Definition isbn_correct_partial_solve_wit_36 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (4 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 4 0 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
.

Definition isbn_correct_partial_solve_wit_37 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (4 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 4 0 14 ((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))) )
.

Definition isbn_correct_partial_solve_wit_38 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
|--
  “ ((Znth 12 l 0) = 88) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (5 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 5 0 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
.

Definition isbn_correct_partial_solve_wit_39 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (5 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 5 0 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
.

Definition isbn_correct_partial_solve_wit_40 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
|--
  “ ((Znth 12 l 0) = (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (5 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 5 0 14 ((@replace_Znth Z) (4) (116) (((@replace_Znth Z) (3) (104) (((@replace_Znth Z) (2) (103) (((@replace_Znth Z) (1) (105) (((@replace_Znth Z) (0) (82) (l)))))))))) )
.

Definition isbn_correct_partial_solve_wit_41 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> 88)) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ ((Znth 12 l 0) <> 88) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) = 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (12 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 12 0 14 l )
.

Definition isbn_correct_partial_solve_wit_42 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (48 <= ((@Znth Z) (12) (l) (0)))) (PreH10 : (((@Znth Z) (12) (l) (0)) <= 57)),
  (CharArray.full s 14 l )
|--
  “ ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (48 <= ((@Znth Z) (12) (l) (0))) ”
  &&  “ (((@Znth Z) (12) (l) (0)) <= 57) ”
  &&  (((s + (12 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 12 0 14 l )
.

Definition isbn_correct_partial_solve_wit_43 :=
forall (l: (@list Z)) (s: Z)  (PreH1 : ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) ))) (PreH2 : ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10)) (PreH3 : (((@Zlength Z) (l)) = 14)) (PreH4 : forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57)))) (PreH5 : (((@Znth Z) (1) (l) (0)) = 45)) (PreH6 : (((@Znth Z) (5) (l) (0)) = 45)) (PreH7 : (((@Znth Z) (11) (l) (0)) = 45)) (PreH8 : (((@Znth Z) (13) (l) (0)) = 0)) (PreH9 : (((@Znth Z) (12) (l) (0)) = 88)),
  (CharArray.full s 14 l )
|--
  “ ((Znth 12 l 0) <> (48 + (((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) )) ”
  &&  “ ((((((((((((Znth 0 l 0) - 48 ) + (2 * ((Znth 2 l 0) - 48 ) ) ) + (3 * ((Znth 3 l 0) - 48 ) ) ) + (4 * ((Znth 4 l 0) - 48 ) ) ) + (5 * ((Znth 6 l 0) - 48 ) ) ) + (6 * ((Znth 7 l 0) - 48 ) ) ) + (7 * ((Znth 8 l 0) - 48 ) ) ) + (8 * ((Znth 9 l 0) - 48 ) ) ) + (9 * ((Znth 10 l 0) - 48 ) ) ) % ( 11 ) ) <> 10) ”
  &&  “ (((@Zlength Z) (l)) = 14) ”
  &&  “ forall (i : Z), (((((0 <= i) /\ (i < 11)) /\ (i <> 1)) /\ (i <> 5)) -> ((48 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= 57))) ”
  &&  “ (((@Znth Z) (1) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (5) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (11) (l) (0)) = 45) ”
  &&  “ (((@Znth Z) (13) (l) (0)) = 0) ”
  &&  “ (((@Znth Z) (12) (l) (0)) = 88) ”
  &&  (((s + (12 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i s 12 0 14 l )
.

Module Type VC_Correct.


Axiom proof_of_isbn_correct_safety_wit_1 : isbn_correct_safety_wit_1.
Axiom proof_of_isbn_correct_safety_wit_2 : isbn_correct_safety_wit_2.
Axiom proof_of_isbn_correct_safety_wit_3 : isbn_correct_safety_wit_3.
Axiom proof_of_isbn_correct_safety_wit_4 : isbn_correct_safety_wit_4.
Axiom proof_of_isbn_correct_safety_wit_5 : isbn_correct_safety_wit_5.
Axiom proof_of_isbn_correct_safety_wit_6 : isbn_correct_safety_wit_6.
Axiom proof_of_isbn_correct_safety_wit_7 : isbn_correct_safety_wit_7.
Axiom proof_of_isbn_correct_safety_wit_8 : isbn_correct_safety_wit_8.
Axiom proof_of_isbn_correct_safety_wit_9 : isbn_correct_safety_wit_9.
Axiom proof_of_isbn_correct_safety_wit_10 : isbn_correct_safety_wit_10.
Axiom proof_of_isbn_correct_safety_wit_11 : isbn_correct_safety_wit_11.
Axiom proof_of_isbn_correct_safety_wit_12 : isbn_correct_safety_wit_12.
Axiom proof_of_isbn_correct_safety_wit_13 : isbn_correct_safety_wit_13.
Axiom proof_of_isbn_correct_safety_wit_14 : isbn_correct_safety_wit_14.
Axiom proof_of_isbn_correct_safety_wit_15 : isbn_correct_safety_wit_15.
Axiom proof_of_isbn_correct_safety_wit_16 : isbn_correct_safety_wit_16.
Axiom proof_of_isbn_correct_safety_wit_17 : isbn_correct_safety_wit_17.
Axiom proof_of_isbn_correct_safety_wit_18 : isbn_correct_safety_wit_18.
Axiom proof_of_isbn_correct_safety_wit_19 : isbn_correct_safety_wit_19.
Axiom proof_of_isbn_correct_safety_wit_20 : isbn_correct_safety_wit_20.
Axiom proof_of_isbn_correct_safety_wit_21 : isbn_correct_safety_wit_21.
Axiom proof_of_isbn_correct_safety_wit_22 : isbn_correct_safety_wit_22.
Axiom proof_of_isbn_correct_safety_wit_23 : isbn_correct_safety_wit_23.
Axiom proof_of_isbn_correct_safety_wit_24 : isbn_correct_safety_wit_24.
Axiom proof_of_isbn_correct_safety_wit_25 : isbn_correct_safety_wit_25.
Axiom proof_of_isbn_correct_safety_wit_26 : isbn_correct_safety_wit_26.
Axiom proof_of_isbn_correct_safety_wit_27 : isbn_correct_safety_wit_27.
Axiom proof_of_isbn_correct_safety_wit_28 : isbn_correct_safety_wit_28.
Axiom proof_of_isbn_correct_safety_wit_29 : isbn_correct_safety_wit_29.
Axiom proof_of_isbn_correct_safety_wit_30 : isbn_correct_safety_wit_30.
Axiom proof_of_isbn_correct_safety_wit_31 : isbn_correct_safety_wit_31.
Axiom proof_of_isbn_correct_safety_wit_32 : isbn_correct_safety_wit_32.
Axiom proof_of_isbn_correct_safety_wit_33 : isbn_correct_safety_wit_33.
Axiom proof_of_isbn_correct_safety_wit_34 : isbn_correct_safety_wit_34.
Axiom proof_of_isbn_correct_safety_wit_35 : isbn_correct_safety_wit_35.
Axiom proof_of_isbn_correct_safety_wit_36 : isbn_correct_safety_wit_36.
Axiom proof_of_isbn_correct_safety_wit_37 : isbn_correct_safety_wit_37.
Axiom proof_of_isbn_correct_safety_wit_38 : isbn_correct_safety_wit_38.
Axiom proof_of_isbn_correct_safety_wit_39 : isbn_correct_safety_wit_39.
Axiom proof_of_isbn_correct_safety_wit_40 : isbn_correct_safety_wit_40.
Axiom proof_of_isbn_correct_safety_wit_41 : isbn_correct_safety_wit_41.
Axiom proof_of_isbn_correct_safety_wit_42 : isbn_correct_safety_wit_42.
Axiom proof_of_isbn_correct_safety_wit_43 : isbn_correct_safety_wit_43.
Axiom proof_of_isbn_correct_safety_wit_44 : isbn_correct_safety_wit_44.
Axiom proof_of_isbn_correct_safety_wit_45 : isbn_correct_safety_wit_45.
Axiom proof_of_isbn_correct_safety_wit_46 : isbn_correct_safety_wit_46.
Axiom proof_of_isbn_correct_safety_wit_47 : isbn_correct_safety_wit_47.
Axiom proof_of_isbn_correct_safety_wit_48 : isbn_correct_safety_wit_48.
Axiom proof_of_isbn_correct_safety_wit_49 : isbn_correct_safety_wit_49.
Axiom proof_of_isbn_correct_safety_wit_50 : isbn_correct_safety_wit_50.
Axiom proof_of_isbn_correct_safety_wit_51 : isbn_correct_safety_wit_51.
Axiom proof_of_isbn_correct_safety_wit_52 : isbn_correct_safety_wit_52.
Axiom proof_of_isbn_correct_safety_wit_53 : isbn_correct_safety_wit_53.
Axiom proof_of_isbn_correct_safety_wit_54 : isbn_correct_safety_wit_54.
Axiom proof_of_isbn_correct_safety_wit_55 : isbn_correct_safety_wit_55.
Axiom proof_of_isbn_correct_safety_wit_56 : isbn_correct_safety_wit_56.
Axiom proof_of_isbn_correct_safety_wit_57 : isbn_correct_safety_wit_57.
Axiom proof_of_isbn_correct_safety_wit_58 : isbn_correct_safety_wit_58.
Axiom proof_of_isbn_correct_safety_wit_59 : isbn_correct_safety_wit_59.
Axiom proof_of_isbn_correct_safety_wit_60 : isbn_correct_safety_wit_60.
Axiom proof_of_isbn_correct_safety_wit_61 : isbn_correct_safety_wit_61.
Axiom proof_of_isbn_correct_safety_wit_62 : isbn_correct_safety_wit_62.
Axiom proof_of_isbn_correct_safety_wit_63 : isbn_correct_safety_wit_63.
Axiom proof_of_isbn_correct_safety_wit_64 : isbn_correct_safety_wit_64.
Axiom proof_of_isbn_correct_safety_wit_65 : isbn_correct_safety_wit_65.
Axiom proof_of_isbn_correct_safety_wit_66 : isbn_correct_safety_wit_66.
Axiom proof_of_isbn_correct_safety_wit_67 : isbn_correct_safety_wit_67.
Axiom proof_of_isbn_correct_safety_wit_68 : isbn_correct_safety_wit_68.
Axiom proof_of_isbn_correct_safety_wit_69 : isbn_correct_safety_wit_69.
Axiom proof_of_isbn_correct_safety_wit_70 : isbn_correct_safety_wit_70.
Axiom proof_of_isbn_correct_safety_wit_71 : isbn_correct_safety_wit_71.
Axiom proof_of_isbn_correct_safety_wit_72 : isbn_correct_safety_wit_72.
Axiom proof_of_isbn_correct_safety_wit_73 : isbn_correct_safety_wit_73.
Axiom proof_of_isbn_correct_safety_wit_74 : isbn_correct_safety_wit_74.
Axiom proof_of_isbn_correct_safety_wit_75 : isbn_correct_safety_wit_75.
Axiom proof_of_isbn_correct_safety_wit_76 : isbn_correct_safety_wit_76.
Axiom proof_of_isbn_correct_safety_wit_77 : isbn_correct_safety_wit_77.
Axiom proof_of_isbn_correct_safety_wit_78 : isbn_correct_safety_wit_78.
Axiom proof_of_isbn_correct_safety_wit_79 : isbn_correct_safety_wit_79.
Axiom proof_of_isbn_correct_safety_wit_80 : isbn_correct_safety_wit_80.
Axiom proof_of_isbn_correct_safety_wit_81 : isbn_correct_safety_wit_81.
Axiom proof_of_isbn_correct_safety_wit_82 : isbn_correct_safety_wit_82.
Axiom proof_of_isbn_correct_safety_wit_83 : isbn_correct_safety_wit_83.
Axiom proof_of_isbn_correct_safety_wit_84 : isbn_correct_safety_wit_84.
Axiom proof_of_isbn_correct_safety_wit_85 : isbn_correct_safety_wit_85.
Axiom proof_of_isbn_correct_safety_wit_86 : isbn_correct_safety_wit_86.
Axiom proof_of_isbn_correct_safety_wit_87 : isbn_correct_safety_wit_87.
Axiom proof_of_isbn_correct_safety_wit_88 : isbn_correct_safety_wit_88.
Axiom proof_of_isbn_correct_safety_wit_89 : isbn_correct_safety_wit_89.
Axiom proof_of_isbn_correct_safety_wit_90 : isbn_correct_safety_wit_90.
Axiom proof_of_isbn_correct_safety_wit_91 : isbn_correct_safety_wit_91.
Axiom proof_of_isbn_correct_safety_wit_92 : isbn_correct_safety_wit_92.
Axiom proof_of_isbn_correct_safety_wit_93 : isbn_correct_safety_wit_93.
Axiom proof_of_isbn_correct_safety_wit_94 : isbn_correct_safety_wit_94.
Axiom proof_of_isbn_correct_safety_wit_95 : isbn_correct_safety_wit_95.
Axiom proof_of_isbn_correct_safety_wit_96 : isbn_correct_safety_wit_96.
Axiom proof_of_isbn_correct_safety_wit_97 : isbn_correct_safety_wit_97.
Axiom proof_of_isbn_correct_safety_wit_98 : isbn_correct_safety_wit_98.
Axiom proof_of_isbn_correct_safety_wit_99 : isbn_correct_safety_wit_99.
Axiom proof_of_isbn_correct_safety_wit_100 : isbn_correct_safety_wit_100.
Axiom proof_of_isbn_correct_safety_wit_101 : isbn_correct_safety_wit_101.
Axiom proof_of_isbn_correct_safety_wit_102 : isbn_correct_safety_wit_102.
Axiom proof_of_isbn_correct_safety_wit_103 : isbn_correct_safety_wit_103.
Axiom proof_of_isbn_correct_safety_wit_104 : isbn_correct_safety_wit_104.
Axiom proof_of_isbn_correct_safety_wit_105 : isbn_correct_safety_wit_105.
Axiom proof_of_isbn_correct_safety_wit_106 : isbn_correct_safety_wit_106.
Axiom proof_of_isbn_correct_safety_wit_107 : isbn_correct_safety_wit_107.
Axiom proof_of_isbn_correct_safety_wit_108 : isbn_correct_safety_wit_108.
Axiom proof_of_isbn_correct_safety_wit_109 : isbn_correct_safety_wit_109.
Axiom proof_of_isbn_correct_safety_wit_110 : isbn_correct_safety_wit_110.
Axiom proof_of_isbn_correct_safety_wit_111 : isbn_correct_safety_wit_111.
Axiom proof_of_isbn_correct_safety_wit_112 : isbn_correct_safety_wit_112.
Axiom proof_of_isbn_correct_safety_wit_113 : isbn_correct_safety_wit_113.
Axiom proof_of_isbn_correct_safety_wit_114 : isbn_correct_safety_wit_114.
Axiom proof_of_isbn_correct_safety_wit_115 : isbn_correct_safety_wit_115.
Axiom proof_of_isbn_correct_safety_wit_116 : isbn_correct_safety_wit_116.
Axiom proof_of_isbn_correct_safety_wit_117 : isbn_correct_safety_wit_117.
Axiom proof_of_isbn_correct_safety_wit_118 : isbn_correct_safety_wit_118.
Axiom proof_of_isbn_correct_safety_wit_119 : isbn_correct_safety_wit_119.
Axiom proof_of_isbn_correct_safety_wit_120 : isbn_correct_safety_wit_120.
Axiom proof_of_isbn_correct_safety_wit_121 : isbn_correct_safety_wit_121.
Axiom proof_of_isbn_correct_safety_wit_122 : isbn_correct_safety_wit_122.
Axiom proof_of_isbn_correct_safety_wit_123 : isbn_correct_safety_wit_123.
Axiom proof_of_isbn_correct_safety_wit_124 : isbn_correct_safety_wit_124.
Axiom proof_of_isbn_correct_safety_wit_125 : isbn_correct_safety_wit_125.
Axiom proof_of_isbn_correct_safety_wit_126 : isbn_correct_safety_wit_126.
Axiom proof_of_isbn_correct_safety_wit_127 : isbn_correct_safety_wit_127.
Axiom proof_of_isbn_correct_safety_wit_128 : isbn_correct_safety_wit_128.
Axiom proof_of_isbn_correct_safety_wit_129 : isbn_correct_safety_wit_129.
Axiom proof_of_isbn_correct_safety_wit_130 : isbn_correct_safety_wit_130.
Axiom proof_of_isbn_correct_safety_wit_131 : isbn_correct_safety_wit_131.
Axiom proof_of_isbn_correct_safety_wit_132 : isbn_correct_safety_wit_132.
Axiom proof_of_isbn_correct_safety_wit_133 : isbn_correct_safety_wit_133.
Axiom proof_of_isbn_correct_safety_wit_134 : isbn_correct_safety_wit_134.
Axiom proof_of_isbn_correct_safety_wit_135 : isbn_correct_safety_wit_135.
Axiom proof_of_isbn_correct_safety_wit_136 : isbn_correct_safety_wit_136.
Axiom proof_of_isbn_correct_safety_wit_137 : isbn_correct_safety_wit_137.
Axiom proof_of_isbn_correct_safety_wit_138 : isbn_correct_safety_wit_138.
Axiom proof_of_isbn_correct_safety_wit_139 : isbn_correct_safety_wit_139.
Axiom proof_of_isbn_correct_safety_wit_140 : isbn_correct_safety_wit_140.
Axiom proof_of_isbn_correct_safety_wit_141 : isbn_correct_safety_wit_141.
Axiom proof_of_isbn_correct_safety_wit_142 : isbn_correct_safety_wit_142.
Axiom proof_of_isbn_correct_safety_wit_143 : isbn_correct_safety_wit_143.
Axiom proof_of_isbn_correct_safety_wit_144 : isbn_correct_safety_wit_144.
Axiom proof_of_isbn_correct_safety_wit_145 : isbn_correct_safety_wit_145.
Axiom proof_of_isbn_correct_safety_wit_146 : isbn_correct_safety_wit_146.
Axiom proof_of_isbn_correct_safety_wit_147 : isbn_correct_safety_wit_147.
Axiom proof_of_isbn_correct_safety_wit_148 : isbn_correct_safety_wit_148.
Axiom proof_of_isbn_correct_safety_wit_149 : isbn_correct_safety_wit_149.
Axiom proof_of_isbn_correct_safety_wit_150 : isbn_correct_safety_wit_150.
Axiom proof_of_isbn_correct_safety_wit_151 : isbn_correct_safety_wit_151.
Axiom proof_of_isbn_correct_safety_wit_152 : isbn_correct_safety_wit_152.
Axiom proof_of_isbn_correct_safety_wit_153 : isbn_correct_safety_wit_153.
Axiom proof_of_isbn_correct_safety_wit_154 : isbn_correct_safety_wit_154.
Axiom proof_of_isbn_correct_safety_wit_155 : isbn_correct_safety_wit_155.
Axiom proof_of_isbn_correct_safety_wit_156 : isbn_correct_safety_wit_156.
Axiom proof_of_isbn_correct_safety_wit_157 : isbn_correct_safety_wit_157.
Axiom proof_of_isbn_correct_safety_wit_158 : isbn_correct_safety_wit_158.
Axiom proof_of_isbn_correct_safety_wit_159 : isbn_correct_safety_wit_159.
Axiom proof_of_isbn_correct_return_wit_1 : isbn_correct_return_wit_1.
Axiom proof_of_isbn_correct_return_wit_2 : isbn_correct_return_wit_2.
Axiom proof_of_isbn_correct_return_wit_3 : isbn_correct_return_wit_3.
Axiom proof_of_isbn_correct_return_wit_4 : isbn_correct_return_wit_4.
Axiom proof_of_isbn_correct_return_wit_5 : isbn_correct_return_wit_5.
Axiom proof_of_isbn_correct_return_wit_6 : isbn_correct_return_wit_6.
Axiom proof_of_isbn_correct_partial_solve_wit_1 : isbn_correct_partial_solve_wit_1.
Axiom proof_of_isbn_correct_partial_solve_wit_2 : isbn_correct_partial_solve_wit_2.
Axiom proof_of_isbn_correct_partial_solve_wit_3 : isbn_correct_partial_solve_wit_3.
Axiom proof_of_isbn_correct_partial_solve_wit_4 : isbn_correct_partial_solve_wit_4.
Axiom proof_of_isbn_correct_partial_solve_wit_5 : isbn_correct_partial_solve_wit_5.
Axiom proof_of_isbn_correct_partial_solve_wit_6 : isbn_correct_partial_solve_wit_6.
Axiom proof_of_isbn_correct_partial_solve_wit_7 : isbn_correct_partial_solve_wit_7.
Axiom proof_of_isbn_correct_partial_solve_wit_8 : isbn_correct_partial_solve_wit_8.
Axiom proof_of_isbn_correct_partial_solve_wit_9 : isbn_correct_partial_solve_wit_9.
Axiom proof_of_isbn_correct_partial_solve_wit_10 : isbn_correct_partial_solve_wit_10.
Axiom proof_of_isbn_correct_partial_solve_wit_11 : isbn_correct_partial_solve_wit_11.
Axiom proof_of_isbn_correct_partial_solve_wit_12 : isbn_correct_partial_solve_wit_12.
Axiom proof_of_isbn_correct_partial_solve_wit_13 : isbn_correct_partial_solve_wit_13.
Axiom proof_of_isbn_correct_partial_solve_wit_14 : isbn_correct_partial_solve_wit_14.
Axiom proof_of_isbn_correct_partial_solve_wit_15 : isbn_correct_partial_solve_wit_15.
Axiom proof_of_isbn_correct_partial_solve_wit_16 : isbn_correct_partial_solve_wit_16.
Axiom proof_of_isbn_correct_partial_solve_wit_17 : isbn_correct_partial_solve_wit_17.
Axiom proof_of_isbn_correct_partial_solve_wit_18 : isbn_correct_partial_solve_wit_18.
Axiom proof_of_isbn_correct_partial_solve_wit_19 : isbn_correct_partial_solve_wit_19.
Axiom proof_of_isbn_correct_partial_solve_wit_20 : isbn_correct_partial_solve_wit_20.
Axiom proof_of_isbn_correct_partial_solve_wit_21 : isbn_correct_partial_solve_wit_21.
Axiom proof_of_isbn_correct_partial_solve_wit_22 : isbn_correct_partial_solve_wit_22.
Axiom proof_of_isbn_correct_partial_solve_wit_23 : isbn_correct_partial_solve_wit_23.
Axiom proof_of_isbn_correct_partial_solve_wit_24 : isbn_correct_partial_solve_wit_24.
Axiom proof_of_isbn_correct_partial_solve_wit_25 : isbn_correct_partial_solve_wit_25.
Axiom proof_of_isbn_correct_partial_solve_wit_26 : isbn_correct_partial_solve_wit_26.
Axiom proof_of_isbn_correct_partial_solve_wit_27 : isbn_correct_partial_solve_wit_27.
Axiom proof_of_isbn_correct_partial_solve_wit_28 : isbn_correct_partial_solve_wit_28.
Axiom proof_of_isbn_correct_partial_solve_wit_29 : isbn_correct_partial_solve_wit_29.
Axiom proof_of_isbn_correct_partial_solve_wit_30 : isbn_correct_partial_solve_wit_30.
Axiom proof_of_isbn_correct_partial_solve_wit_31 : isbn_correct_partial_solve_wit_31.
Axiom proof_of_isbn_correct_partial_solve_wit_32 : isbn_correct_partial_solve_wit_32.
Axiom proof_of_isbn_correct_partial_solve_wit_33 : isbn_correct_partial_solve_wit_33.
Axiom proof_of_isbn_correct_partial_solve_wit_34 : isbn_correct_partial_solve_wit_34.
Axiom proof_of_isbn_correct_partial_solve_wit_35 : isbn_correct_partial_solve_wit_35.
Axiom proof_of_isbn_correct_partial_solve_wit_36 : isbn_correct_partial_solve_wit_36.
Axiom proof_of_isbn_correct_partial_solve_wit_37 : isbn_correct_partial_solve_wit_37.
Axiom proof_of_isbn_correct_partial_solve_wit_38 : isbn_correct_partial_solve_wit_38.
Axiom proof_of_isbn_correct_partial_solve_wit_39 : isbn_correct_partial_solve_wit_39.
Axiom proof_of_isbn_correct_partial_solve_wit_40 : isbn_correct_partial_solve_wit_40.
Axiom proof_of_isbn_correct_partial_solve_wit_41 : isbn_correct_partial_solve_wit_41.
Axiom proof_of_isbn_correct_partial_solve_wit_42 : isbn_correct_partial_solve_wit_42.
Axiom proof_of_isbn_correct_partial_solve_wit_43 : isbn_correct_partial_solve_wit_43.

End VC_Correct.
