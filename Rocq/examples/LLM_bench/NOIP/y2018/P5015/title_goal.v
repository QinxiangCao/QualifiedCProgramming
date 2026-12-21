From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5015 Require Import title_c_program.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5015 Require Import title_c_program_spec.
Import title_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5015.title_lib.
Local Open Scope sac_scope.

(*----- Function count_title -----*)

Definition count_title_safety_wit_1 :=
forall (s: (@list Z)) (title: Z)  (PreH1 : (1 <= ((@Zlength Z) (s)))) (PreH2 : (((@Zlength Z) (s)) <= 7)) (PreH3 : (valid_string s )) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (s)))) -> (((((((48 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 57)) \/ ((65 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 90))) \/ ((97 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 122))) \/ (((@Znth Z) (k) (s) (0)) = 32)) \/ (((@Znth Z) (k) (s) (0)) = 10)) \/ (((@Znth Z) (k) (s) (0)) = 13)))),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "title" ) )) # Ptr  |-> title)
  **  (store_string title s )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_title_safety_wit_2 :=
forall (s: (@list Z)) (title: Z)  (PreH1 : (1 <= ((@Zlength Z) (s)))) (PreH2 : (((@Zlength Z) (s)) <= 7)) (PreH3 : (valid_string s )) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (s)))) -> (((((((48 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 57)) \/ ((65 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 90))) \/ ((97 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 122))) \/ (((@Znth Z) (k) (s) (0)) = 32)) \/ (((@Znth Z) (k) (s) (0)) = 10)) \/ (((@Znth Z) (k) (s) (0)) = 13)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "title" ) )) # Ptr  |-> title)
  **  (store_string title s )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_title_safety_wit_3 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : (valid_string s )) (PreH2 : (1 <= ((@Zlength Z) (s)))) (PreH3 : (((@Zlength Z) (s)) <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (s)))) (PreH6 : (0 <= count)) (PreH7 : (count <= i)) (PreH8 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH9 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition count_title_safety_wit_4 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 32)) (PreH2 : (valid_string s )) (PreH3 : (1 <= ((@Zlength Z) (s)))) (PreH4 : (((@Zlength Z) (s)) <= 7)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (s)))) (PreH7 : (0 <= count)) (PreH8 : (count <= i)) (PreH9 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH10 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition count_title_safety_wit_5 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 10)) (PreH2 : ((Znth i (c_string (s)) 0) <> 32)) (PreH3 : (valid_string s )) (PreH4 : (1 <= ((@Zlength Z) (s)))) (PreH5 : (((@Zlength Z) (s)) <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (s)))) (PreH8 : (0 <= count)) (PreH9 : (count <= i)) (PreH10 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH11 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ (13 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 13) ”
.

Definition count_title_safety_wit_6 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition count_title_safety_wit_7 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_title_safety_wit_8 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  (store_string title s )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_title_safety_wit_9 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  (store_string title s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_title_safety_wit_10 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 10)) (PreH2 : ((Znth i (c_string (s)) 0) <> 32)) (PreH3 : (valid_string s )) (PreH4 : (1 <= ((@Zlength Z) (s)))) (PreH5 : (((@Zlength Z) (s)) <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (s)))) (PreH8 : (0 <= count)) (PreH9 : (count <= i)) (PreH10 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH11 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_title_safety_wit_11 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 10)) (PreH2 : ((Znth i (c_string (s)) 0) <> 32)) (PreH3 : (valid_string s )) (PreH4 : (1 <= ((@Zlength Z) (s)))) (PreH5 : (((@Zlength Z) (s)) <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (s)))) (PreH8 : (0 <= count)) (PreH9 : (count <= i)) (PreH10 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH11 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_title_safety_wit_12 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 32)) (PreH2 : (valid_string s )) (PreH3 : (1 <= ((@Zlength Z) (s)))) (PreH4 : (((@Zlength Z) (s)) <= 7)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (s)))) (PreH7 : (0 <= count)) (PreH8 : (count <= i)) (PreH9 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH10 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_title_safety_wit_13 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 32)) (PreH2 : (valid_string s )) (PreH3 : (1 <= ((@Zlength Z) (s)))) (PreH4 : (((@Zlength Z) (s)) <= 7)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (s)))) (PreH7 : (0 <= count)) (PreH8 : (count <= i)) (PreH9 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH10 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_title_safety_wit_14 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition count_title_safety_wit_15 :=
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  ((( &( "title" ) )) # Ptr  |-> title)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (store_string title s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_title_entail_wit_1 :=
(
forall (s: (@list Z)) (title: Z)  (PreH1 : (1 <= ((@Zlength Z) (s)))) (PreH2 : (((@Zlength Z) (s)) <= 7)) (PreH3 : (valid_string s )) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (s)))) -> (((((((48 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 57)) \/ ((65 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 90))) \/ ((97 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 122))) \/ (((@Znth Z) (k) (s) (0)) = 32)) \/ (((@Znth Z) (k) (s) (0)) = 10)) \/ (((@Znth Z) (k) (s) (0)) = 13)))),
  (store_string title s )
|--
  “ (valid_string s ) ”
  &&  “ (1 <= ((@Zlength Z) (s))) ”
  &&  “ (((@Zlength Z) (s)) <= 7) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (s))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = (TitleCount (((@sublist Z) (0) (0) (s))))) ”
  &&  (store_string title s )
) \/
(
forall (s: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (s)))) (PreH2 : (((@Zlength Z) (s)) <= 7)) (PreH3 : (valid_string s )) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (s)))) -> (((((((48 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 57)) \/ ((65 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 90))) \/ ((97 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 122))) \/ (((@Znth Z) (k) (s) (0)) = 32)) \/ (((@Znth Z) (k) (s) (0)) = 10)) \/ (((@Znth Z) (k) (s) (0)) = 13)))),
  TT && emp 
|--
  “ (0 = (TitleCount (((@sublist Z) (0) (0) (s))))) ”
  &&  emp
).

Definition count_title_entail_wit_1_split_goal_1 :=
forall (s: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (s)))) (PreH2 : (((@Zlength Z) (s)) <= 7)) (PreH3 : (valid_string s )) (PreH4 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (s)))) -> (((((((48 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 57)) \/ ((65 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 90))) \/ ((97 <= ((@Znth Z) (k) (s) (0))) /\ (((@Znth Z) (k) (s) (0)) <= 122))) \/ (((@Znth Z) (k) (s) (0)) = 32)) \/ (((@Znth Z) (k) (s) (0)) = 10)) \/ (((@Znth Z) (k) (s) (0)) = 13)))),
  (0 = (TitleCount (((@sublist Z) (0) (0) (s)))))
.

Definition count_title_entail_wit_2_1 :=
(
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  (store_string title s )
|--
  “ (valid_string s ) ”
  &&  “ (1 <= ((@Zlength Z) (s))) ”
  &&  “ (((@Zlength Z) (s)) <= 7) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (s))) ”
  &&  “ (0 <= (count + 1 )) ”
  &&  “ ((count + 1 ) <= (i + 1 )) ”
  &&  “ ((count + 1 ) = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s))))) ”
  &&  (store_string title s )
) \/
(
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  TT && emp 
|--
  “ ((count + 1 ) = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s))))) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (s))) ”
  &&  emp
).

Definition count_title_entail_wit_2_1_split_goal_1 :=
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  ((count + 1 ) = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s)))))
.

Definition count_title_entail_wit_2_1_split_goal_2 :=
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) <> 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  ((i + 1 ) <= ((@Zlength Z) (s)))
.

Definition count_title_entail_wit_2_2 :=
(
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 10)) (PreH2 : ((Znth i (c_string (s)) 0) <> 32)) (PreH3 : (valid_string s )) (PreH4 : (1 <= ((@Zlength Z) (s)))) (PreH5 : (((@Zlength Z) (s)) <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (s)))) (PreH8 : (0 <= count)) (PreH9 : (count <= i)) (PreH10 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH11 : ((Znth i (c_string (s)) 0) <> 0)),
  (store_string title s )
|--
  “ (valid_string s ) ”
  &&  “ (1 <= ((@Zlength Z) (s))) ”
  &&  “ (((@Zlength Z) (s)) <= 7) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (s))) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= (i + 1 )) ”
  &&  “ (count = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s))))) ”
  &&  (store_string title s )
) \/
(
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 10)) (PreH2 : ((Znth i (c_string (s)) 0) <> 32)) (PreH3 : (valid_string s )) (PreH4 : (1 <= ((@Zlength Z) (s)))) (PreH5 : (((@Zlength Z) (s)) <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (s)))) (PreH8 : (0 <= count)) (PreH9 : (count <= i)) (PreH10 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH11 : ((Znth i (c_string (s)) 0) <> 0)),
  TT && emp 
|--
  “ (count = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s))))) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (s))) ”
  &&  emp
).

Definition count_title_entail_wit_2_2_split_goal_1 :=
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 10)) (PreH2 : ((Znth i (c_string (s)) 0) <> 32)) (PreH3 : (valid_string s )) (PreH4 : (1 <= ((@Zlength Z) (s)))) (PreH5 : (((@Zlength Z) (s)) <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (s)))) (PreH8 : (0 <= count)) (PreH9 : (count <= i)) (PreH10 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH11 : ((Znth i (c_string (s)) 0) <> 0)),
  (count = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s)))))
.

Definition count_title_entail_wit_2_2_split_goal_2 :=
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 10)) (PreH2 : ((Znth i (c_string (s)) 0) <> 32)) (PreH3 : (valid_string s )) (PreH4 : (1 <= ((@Zlength Z) (s)))) (PreH5 : (((@Zlength Z) (s)) <= 7)) (PreH6 : (0 <= i)) (PreH7 : (i <= ((@Zlength Z) (s)))) (PreH8 : (0 <= count)) (PreH9 : (count <= i)) (PreH10 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH11 : ((Znth i (c_string (s)) 0) <> 0)),
  ((i + 1 ) <= ((@Zlength Z) (s)))
.

Definition count_title_entail_wit_2_3 :=
(
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 32)) (PreH2 : (valid_string s )) (PreH3 : (1 <= ((@Zlength Z) (s)))) (PreH4 : (((@Zlength Z) (s)) <= 7)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (s)))) (PreH7 : (0 <= count)) (PreH8 : (count <= i)) (PreH9 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH10 : ((Znth i (c_string (s)) 0) <> 0)),
  (store_string title s )
|--
  “ (valid_string s ) ”
  &&  “ (1 <= ((@Zlength Z) (s))) ”
  &&  “ (((@Zlength Z) (s)) <= 7) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (s))) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= (i + 1 )) ”
  &&  “ (count = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s))))) ”
  &&  (store_string title s )
) \/
(
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 32)) (PreH2 : (valid_string s )) (PreH3 : (1 <= ((@Zlength Z) (s)))) (PreH4 : (((@Zlength Z) (s)) <= 7)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (s)))) (PreH7 : (0 <= count)) (PreH8 : (count <= i)) (PreH9 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH10 : ((Znth i (c_string (s)) 0) <> 0)),
  TT && emp 
|--
  “ (count = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s))))) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (s))) ”
  &&  emp
).

Definition count_title_entail_wit_2_3_split_goal_1 :=
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 32)) (PreH2 : (valid_string s )) (PreH3 : (1 <= ((@Zlength Z) (s)))) (PreH4 : (((@Zlength Z) (s)) <= 7)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (s)))) (PreH7 : (0 <= count)) (PreH8 : (count <= i)) (PreH9 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH10 : ((Znth i (c_string (s)) 0) <> 0)),
  (count = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s)))))
.

Definition count_title_entail_wit_2_3_split_goal_2 :=
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 32)) (PreH2 : (valid_string s )) (PreH3 : (1 <= ((@Zlength Z) (s)))) (PreH4 : (((@Zlength Z) (s)) <= 7)) (PreH5 : (0 <= i)) (PreH6 : (i <= ((@Zlength Z) (s)))) (PreH7 : (0 <= count)) (PreH8 : (count <= i)) (PreH9 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH10 : ((Znth i (c_string (s)) 0) <> 0)),
  ((i + 1 ) <= ((@Zlength Z) (s)))
.

Definition count_title_entail_wit_2_4 :=
(
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  (store_string title s )
|--
  “ (valid_string s ) ”
  &&  “ (1 <= ((@Zlength Z) (s))) ”
  &&  “ (((@Zlength Z) (s)) <= 7) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (s))) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= (i + 1 )) ”
  &&  “ (count = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s))))) ”
  &&  (store_string title s )
) \/
(
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  TT && emp 
|--
  “ (count = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s))))) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (s))) ”
  &&  emp
).

Definition count_title_entail_wit_2_4_split_goal_1 :=
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  (count = (TitleCount (((@sublist Z) (0) ((i + 1 )) (s)))))
.

Definition count_title_entail_wit_2_4_split_goal_2 :=
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : ((Znth i (c_string (s)) 0) = 13)) (PreH2 : ((Znth i (c_string (s)) 0) <> 10)) (PreH3 : ((Znth i (c_string (s)) 0) <> 32)) (PreH4 : (valid_string s )) (PreH5 : (1 <= ((@Zlength Z) (s)))) (PreH6 : (((@Zlength Z) (s)) <= 7)) (PreH7 : (0 <= i)) (PreH8 : (i <= ((@Zlength Z) (s)))) (PreH9 : (0 <= count)) (PreH10 : (count <= i)) (PreH11 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH12 : ((Znth i (c_string (s)) 0) <> 0)),
  ((i + 1 ) <= ((@Zlength Z) (s)))
.

Definition count_title_return_wit_1 :=
(
forall (s: (@list Z)) (title: Z) (i: Z) (count: Z)  (PreH1 : (valid_string s )) (PreH2 : (1 <= ((@Zlength Z) (s)))) (PreH3 : (((@Zlength Z) (s)) <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (s)))) (PreH6 : (0 <= count)) (PreH7 : (count <= i)) (PreH8 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH9 : ((Znth i (c_string (s)) 0) = 0)),
  (store_string title s )
|--
  “ (count = (TitleCount (s))) ”
  &&  (store_string title s )
) \/
(
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : (valid_string s )) (PreH2 : (1 <= ((@Zlength Z) (s)))) (PreH3 : (((@Zlength Z) (s)) <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (s)))) (PreH6 : (0 <= count)) (PreH7 : (count <= i)) (PreH8 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH9 : ((Znth i (c_string (s)) 0) = 0)),
  TT && emp 
|--
  “ (count = (TitleCount (s))) ”
  &&  emp
).

Definition count_title_return_wit_1_split_goal_1 :=
forall (s: (@list Z)) (i: Z) (count: Z)  (PreH1 : (valid_string s )) (PreH2 : (1 <= ((@Zlength Z) (s)))) (PreH3 : (((@Zlength Z) (s)) <= 7)) (PreH4 : (0 <= i)) (PreH5 : (i <= ((@Zlength Z) (s)))) (PreH6 : (0 <= count)) (PreH7 : (count <= i)) (PreH8 : (count = (TitleCount (((@sublist Z) (0) (i) (s)))))) (PreH9 : ((Znth i (c_string (s)) 0) = 0)),
  (count = (TitleCount (s)))
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_count_title_safety_wit_1 : count_title_safety_wit_1.
Axiom proof_of_count_title_safety_wit_2 : count_title_safety_wit_2.
Axiom proof_of_count_title_safety_wit_3 : count_title_safety_wit_3.
Axiom proof_of_count_title_safety_wit_4 : count_title_safety_wit_4.
Axiom proof_of_count_title_safety_wit_5 : count_title_safety_wit_5.
Axiom proof_of_count_title_safety_wit_6 : count_title_safety_wit_6.
Axiom proof_of_count_title_safety_wit_7 : count_title_safety_wit_7.
Axiom proof_of_count_title_safety_wit_8 : count_title_safety_wit_8.
Axiom proof_of_count_title_safety_wit_9 : count_title_safety_wit_9.
Axiom proof_of_count_title_safety_wit_10 : count_title_safety_wit_10.
Axiom proof_of_count_title_safety_wit_11 : count_title_safety_wit_11.
Axiom proof_of_count_title_safety_wit_12 : count_title_safety_wit_12.
Axiom proof_of_count_title_safety_wit_13 : count_title_safety_wit_13.
Axiom proof_of_count_title_safety_wit_14 : count_title_safety_wit_14.
Axiom proof_of_count_title_safety_wit_15 : count_title_safety_wit_15.
Axiom proof_of_count_title_entail_wit_1 : count_title_entail_wit_1.
Axiom proof_of_count_title_entail_wit_2_1 : count_title_entail_wit_2_1.
Axiom proof_of_count_title_entail_wit_2_2 : count_title_entail_wit_2_2.
Axiom proof_of_count_title_entail_wit_2_3 : count_title_entail_wit_2_3.
Axiom proof_of_count_title_entail_wit_2_4 : count_title_entail_wit_2_4.
Axiom proof_of_count_title_return_wit_1 : count_title_return_wit_1.

End VC_Correct.
