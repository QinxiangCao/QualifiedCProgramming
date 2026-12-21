From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strcmp_c_program.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strcmp_c_program_spec.
Import strcmp_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac_scope.

(*----- Function strcmp -----*)

Definition strcmp_safety_wit_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z)  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : ((string_length (str1)) < INT_MAX)) (PreH4 : ((string_length (str2)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcmp_safety_wit_2 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : ((string_length (str1)) < INT_MAX)) (PreH4 : ((string_length (str2)) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (str1)))) (PreH7 : (i <= (string_length (str2)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcmp_safety_wit_3 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strcmp_safety_wit_4 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strcmp_safety_wit_5 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
).

Definition strcmp_safety_wit_5_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
.

Definition strcmp_safety_wit_5_split_goal_2 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
.

Definition strcmp_safety_wit_6 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = 0)) (PreH2 : (valid_string str1 )) (PreH3 : (valid_string str2 )) (PreH4 : ((string_length (str1)) < INT_MAX)) (PreH5 : ((string_length (str2)) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (str1)))) (PreH8 : (i <= (string_length (str2)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = 0)) (PreH2 : (valid_string str1 )) (PreH3 : (valid_string str2 )) (PreH4 : ((string_length (str1)) < INT_MAX)) (PreH5 : ((string_length (str2)) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (str1)))) (PreH8 : (i <= (string_length (str2)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
).

Definition strcmp_safety_wit_6_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = 0)) (PreH2 : (valid_string str1 )) (PreH3 : (valid_string str2 )) (PreH4 : ((string_length (str1)) < INT_MAX)) (PreH5 : ((string_length (str2)) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (str1)))) (PreH8 : (i <= (string_length (str2)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
.

Definition strcmp_safety_wit_6_split_goal_2 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = 0)) (PreH2 : (valid_string str1 )) (PreH3 : (valid_string str2 )) (PreH4 : ((string_length (str1)) < INT_MAX)) (PreH5 : ((string_length (str2)) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (str1)))) (PreH8 : (i <= (string_length (str2)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
.

Definition strcmp_entail_wit_1 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z)  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : ((string_length (str1)) < INT_MAX)) (PreH4 : ((string_length (str2)) < INT_MAX)),
  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (valid_string str1 ) ”
  &&  “ (valid_string str2 ) ”
  &&  “ ((string_length (str1)) < INT_MAX) ”
  &&  “ ((string_length (str2)) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (string_length (str1))) ”
  &&  “ (0 <= (string_length (str2))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0)))) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )
) \/
(
forall (str1: (@list Z)) (str2: (@list Z))  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : ((string_length (str1)) < INT_MAX)) (PreH4 : ((string_length (str2)) < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0)))) ”
  &&  “ (0 <= (string_length (str2))) ”
  &&  “ (0 <= (string_length (str1))) ”
  &&  emp
).

Definition strcmp_entail_wit_1_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z))  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : ((string_length (str1)) < INT_MAX)) (PreH4 : ((string_length (str2)) < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))
.

Definition strcmp_entail_wit_1_split_goal_2 :=
forall (str1: (@list Z)) (str2: (@list Z))  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : ((string_length (str1)) < INT_MAX)) (PreH4 : ((string_length (str2)) < INT_MAX)),
  (0 <= (string_length (str2)))
.

Definition strcmp_entail_wit_1_split_goal_3 :=
forall (str1: (@list Z)) (str2: (@list Z))  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : ((string_length (str1)) < INT_MAX)) (PreH4 : ((string_length (str2)) < INT_MAX)),
  (0 <= (string_length (str1)))
.

Definition strcmp_entail_wit_2 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (valid_string str1 ) ”
  &&  “ (valid_string str2 ) ”
  &&  “ ((string_length (str1)) < INT_MAX) ”
  &&  “ ((string_length (str2)) < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (string_length (str1))) ”
  &&  “ ((i + 1 ) <= (string_length (str2))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0)))) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  TT && emp 
|--
  “ ((i + 1 ) <= (string_length (str2))) ”
  &&  “ ((i + 1 ) <= (string_length (str1))) ”
  &&  emp
).

Definition strcmp_entail_wit_2_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((i + 1 ) <= (string_length (str2)))
.

Definition strcmp_entail_wit_2_split_goal_2 :=
forall (str1: (@list Z)) (str2: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((i + 1 ) <= (string_length (str1)))
.

Definition strcmp_return_wit_1 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = 0)) (PreH2 : (valid_string str1 )) (PreH3 : (valid_string str2 )) (PreH4 : ((string_length (str1)) < INT_MAX)) (PreH5 : ((string_length (str2)) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (str1)))) (PreH8 : (i <= (string_length (str2)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (strcmp_result str1 str2 ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) ) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = 0)) (PreH2 : (valid_string str1 )) (PreH3 : (valid_string str2 )) (PreH4 : ((string_length (str1)) < INT_MAX)) (PreH5 : ((string_length (str2)) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (str1)))) (PreH8 : (i <= (string_length (str2)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  TT && emp 
|--
  “ (strcmp_result str1 str2 (0 - (Znth i (c_string (str2)) 0) ) ) ”
  &&  emp
).

Definition strcmp_return_wit_1_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = 0)) (PreH2 : (valid_string str1 )) (PreH3 : (valid_string str2 )) (PreH4 : ((string_length (str1)) < INT_MAX)) (PreH5 : ((string_length (str2)) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (str1)))) (PreH8 : (i <= (string_length (str2)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (strcmp_result str1 str2 (0 - (Znth i (c_string (str2)) 0) ) )
.

Definition strcmp_return_wit_2 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (strcmp_result str1 str2 ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) ) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  TT && emp 
|--
  “ (strcmp_result str1 str2 ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) ) ”
  &&  emp
).

Definition strcmp_return_wit_2_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str1)))) (PreH9 : (i <= (string_length (str2)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (strcmp_result str1 str2 ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) )
.

(*----- Function strncmp -----*)

Definition strncmp_safety_wit_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z)  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncmp_safety_wit_2 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (valid_string str1 )) (PreH3 : (valid_string str2 )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((string_length (str1)) < INT_MAX)) (PreH7 : ((string_length (str2)) < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (i <= (string_length (str1)))) (PreH11 : (i <= (string_length (str2)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncmp_safety_wit_3 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strncmp_safety_wit_4 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strncmp_safety_wit_5 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : ((Znth i (c_string (str1)) 0) = 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ False ”
.

Definition strncmp_safety_wit_6 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : (i >= n)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((string_length (str1)) < INT_MAX)) (PreH8 : ((string_length (str2)) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= (string_length (str1)))) (PreH12 : (i <= (string_length (str2)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ False ”
.

Definition strncmp_safety_wit_7 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH3 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (valid_string str1 )) (PreH6 : (valid_string str2 )) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((string_length (str1)) < INT_MAX)) (PreH10 : ((string_length (str2)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= (string_length (str1)))) (PreH14 : (i <= (string_length (str2)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ False ”
.

Definition strncmp_safety_wit_8 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((string_length (str1)) < INT_MAX)) (PreH8 : ((string_length (str2)) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= (string_length (str1)))) (PreH12 : (i <= (string_length (str2)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncmp_safety_wit_9 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH3 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (valid_string str1 )) (PreH6 : (valid_string str2 )) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((string_length (str1)) < INT_MAX)) (PreH10 : ((string_length (str2)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= (string_length (str1)))) (PreH14 : (i <= (string_length (str2)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH3 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (valid_string str1 )) (PreH6 : (valid_string str2 )) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((string_length (str1)) < INT_MAX)) (PreH10 : ((string_length (str2)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= (string_length (str1)))) (PreH14 : (i <= (string_length (str2)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
).

Definition strncmp_safety_wit_9_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH3 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (valid_string str1 )) (PreH6 : (valid_string str2 )) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((string_length (str1)) < INT_MAX)) (PreH10 : ((string_length (str2)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= (string_length (str1)))) (PreH14 : (i <= (string_length (str2)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
.

Definition strncmp_safety_wit_9_split_goal_2 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH3 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (valid_string str1 )) (PreH6 : (valid_string str2 )) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((string_length (str1)) < INT_MAX)) (PreH10 : ((string_length (str2)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= (string_length (str1)))) (PreH14 : (i <= (string_length (str2)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
.

Definition strncmp_safety_wit_10 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) = 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) = 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
).

Definition strncmp_safety_wit_10_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) = 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) <= INT_MAX) ”
.

Definition strncmp_safety_wit_10_split_goal_2 :=
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) = 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s1" ) )) # Ptr  |-> s1)
  **  ((( &( "s2" ) )) # Ptr  |-> s2)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ ((INT_MIN) <= ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) )) ”
.

Definition strncmp_entail_wit_1 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z)  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)),
  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (valid_string str1 ) ”
  &&  “ (valid_string str2 ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((string_length (str1)) < INT_MAX) ”
  &&  “ ((string_length (str2)) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= (string_length (str1))) ”
  &&  “ (0 <= (string_length (str2))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0)))) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z)  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0)))) ”
  &&  “ (0 <= (string_length (str2))) ”
  &&  “ (0 <= (string_length (str1))) ”
  &&  emp
).

Definition strncmp_entail_wit_1_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z)  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))
.

Definition strncmp_entail_wit_1_split_goal_2 :=
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z)  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)),
  (0 <= (string_length (str2)))
.

Definition strncmp_entail_wit_1_split_goal_3 :=
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z)  (PreH1 : (valid_string str1 )) (PreH2 : (valid_string str2 )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((string_length (str1)) < INT_MAX)) (PreH6 : ((string_length (str2)) < INT_MAX)),
  (0 <= (string_length (str1)))
.

Definition strncmp_entail_wit_2 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (valid_string str1 ) ”
  &&  “ (valid_string str2 ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((string_length (str1)) < INT_MAX) ”
  &&  “ ((string_length (str2)) < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) <= (string_length (str1))) ”
  &&  “ ((i + 1 ) <= (string_length (str2))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0)))) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  TT && emp 
|--
  “ ((i + 1 ) <= (string_length (str2))) ”
  &&  “ ((i + 1 ) <= (string_length (str1))) ”
  &&  emp
).

Definition strncmp_entail_wit_2_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((i + 1 ) <= (string_length (str2)))
.

Definition strncmp_entail_wit_2_split_goal_2 :=
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str1)) 0) = (Znth i (c_string (str2)) 0))) (PreH2 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  ((i + 1 ) <= (string_length (str1)))
.

Definition strncmp_return_wit_1 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) = 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (strncmp_result str1 str2 n ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) ) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) = 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  TT && emp 
|--
  “ (strncmp_result str1 str2 n (0 - (Znth i (c_string (str2)) 0) ) ) ”
  &&  emp
).

Definition strncmp_return_wit_1_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) = 0)) (PreH3 : (i < n)) (PreH4 : (valid_string str1 )) (PreH5 : (valid_string str2 )) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : ((string_length (str1)) < INT_MAX)) (PreH9 : ((string_length (str2)) < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (i <= (string_length (str1)))) (PreH13 : (i <= (string_length (str2)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (strncmp_result str1 str2 n (0 - (Znth i (c_string (str2)) 0) ) )
.

Definition strncmp_return_wit_2 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH3 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (valid_string str1 )) (PreH6 : (valid_string str2 )) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((string_length (str1)) < INT_MAX)) (PreH10 : ((string_length (str2)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= (string_length (str1)))) (PreH14 : (i <= (string_length (str2)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (strncmp_result str1 str2 n ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) ) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH3 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (valid_string str1 )) (PreH6 : (valid_string str2 )) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((string_length (str1)) < INT_MAX)) (PreH10 : ((string_length (str2)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= (string_length (str1)))) (PreH14 : (i <= (string_length (str2)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  TT && emp 
|--
  “ (strncmp_result str1 str2 n ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) ) ”
  &&  emp
).

Definition strncmp_return_wit_2_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i (c_string (str1)) 0) <> (Znth i (c_string (str2)) 0))) (PreH3 : ((Znth i (c_string (str1)) 0) <> 0)) (PreH4 : (i < n)) (PreH5 : (valid_string str1 )) (PreH6 : (valid_string str2 )) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : ((string_length (str1)) < INT_MAX)) (PreH10 : ((string_length (str2)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (i <= (string_length (str1)))) (PreH14 : (i <= (string_length (str2)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (strncmp_result str1 str2 n ((Znth i (c_string (str1)) 0) - (Znth i (c_string (str2)) 0) ) )
.

Definition strncmp_return_wit_3 :=
(
forall (str1: (@list Z)) (str2: (@list Z)) (s1: Z) (s2: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((string_length (str1)) < INT_MAX)) (PreH8 : ((string_length (str2)) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= (string_length (str1)))) (PreH12 : (i <= (string_length (str2)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (store_string s1 str1 )
  **  (store_string s2 str2 )
|--
  “ (strncmp_result str1 str2 n 0 ) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )
) \/
(
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((string_length (str1)) < INT_MAX)) (PreH8 : ((string_length (str2)) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= (string_length (str1)))) (PreH12 : (i <= (string_length (str2)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  TT && emp 
|--
  “ (strncmp_result str1 str2 n 0 ) ”
  &&  emp
).

Definition strncmp_return_wit_3_split_goal_1 :=
forall (str1: (@list Z)) (str2: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (valid_string str1 )) (PreH4 : (valid_string str2 )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((string_length (str1)) < INT_MAX)) (PreH8 : ((string_length (str2)) < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (i <= (string_length (str1)))) (PreH12 : (i <= (string_length (str2)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) ((c_string (str1))) (0)) = ((@Znth Z) (k) ((c_string (str2))) (0))))),
  (strncmp_result str1 str2 n 0 )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_strcmp_safety_wit_1 : strcmp_safety_wit_1.
Axiom proof_of_strcmp_safety_wit_2 : strcmp_safety_wit_2.
Axiom proof_of_strcmp_safety_wit_3 : strcmp_safety_wit_3.
Axiom proof_of_strcmp_safety_wit_4 : strcmp_safety_wit_4.
Axiom proof_of_strcmp_safety_wit_5 : strcmp_safety_wit_5.
Axiom proof_of_strcmp_safety_wit_6 : strcmp_safety_wit_6.
Axiom proof_of_strcmp_entail_wit_1 : strcmp_entail_wit_1.
Axiom proof_of_strcmp_entail_wit_2 : strcmp_entail_wit_2.
Axiom proof_of_strcmp_return_wit_1 : strcmp_return_wit_1.
Axiom proof_of_strcmp_return_wit_2 : strcmp_return_wit_2.
Axiom proof_of_strncmp_safety_wit_1 : strncmp_safety_wit_1.
Axiom proof_of_strncmp_safety_wit_2 : strncmp_safety_wit_2.
Axiom proof_of_strncmp_safety_wit_3 : strncmp_safety_wit_3.
Axiom proof_of_strncmp_safety_wit_4 : strncmp_safety_wit_4.
Axiom proof_of_strncmp_safety_wit_5 : strncmp_safety_wit_5.
Axiom proof_of_strncmp_safety_wit_6 : strncmp_safety_wit_6.
Axiom proof_of_strncmp_safety_wit_7 : strncmp_safety_wit_7.
Axiom proof_of_strncmp_safety_wit_8 : strncmp_safety_wit_8.
Axiom proof_of_strncmp_safety_wit_9 : strncmp_safety_wit_9.
Axiom proof_of_strncmp_safety_wit_10 : strncmp_safety_wit_10.
Axiom proof_of_strncmp_entail_wit_1 : strncmp_entail_wit_1.
Axiom proof_of_strncmp_entail_wit_2 : strncmp_entail_wit_2.
Axiom proof_of_strncmp_return_wit_1 : strncmp_return_wit_1.
Axiom proof_of_strncmp_return_wit_2 : strncmp_return_wit_2.
Axiom proof_of_strncmp_return_wit_3 : strncmp_return_wit_3.

End VC_Correct.
