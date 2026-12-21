From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strlen_c_program.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
From SimpleC.EE.LLM_bench.Engineering.string Require Import strlen_c_program_spec.
Import strlen_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac_scope.

(*----- Function strlen -----*)

Definition strlen_safety_wit_1 :=
forall (str: (@list Z)) (s: Z)  (PreH1 : (valid_string str )) (PreH2 : ((string_length (str)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strlen_safety_wit_2 :=
forall (str: (@list Z)) (s: Z) (i: Z)  (PreH1 : (valid_string str )) (PreH2 : ((string_length (str)) < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (str)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strlen_safety_wit_3 :=
forall (str: (@list Z)) (s: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> 0)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strlen_safety_wit_4 :=
forall (str: (@list Z)) (s: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> 0)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (store_string s str )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strlen_entail_wit_1 :=
(
forall (str: (@list Z)) (s: Z)  (PreH1 : (valid_string str )) (PreH2 : ((string_length (str)) < INT_MAX)),
  (store_string s str )
|--
  “ (valid_string str ) ”
  &&  “ ((string_length (str)) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (string_length (str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (str) (0)) <> 0)) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z))  (PreH1 : (valid_string str )) (PreH2 : ((string_length (str)) < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (str) (0)) <> 0)) ”
  &&  “ (0 <= (string_length (str))) ”
  &&  emp
).

Definition strlen_entail_wit_1_split_goal_1 :=
forall (str: (@list Z))  (PreH1 : (valid_string str )) (PreH2 : ((string_length (str)) < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (str) (0)) <> 0))
.

Definition strlen_entail_wit_1_split_goal_2 :=
forall (str: (@list Z))  (PreH1 : (valid_string str )) (PreH2 : ((string_length (str)) < INT_MAX)),
  (0 <= (string_length (str)))
.

Definition strlen_entail_wit_2 :=
(
forall (str: (@list Z)) (s: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> 0)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  (store_string s str )
|--
  “ (valid_string str ) ”
  &&  “ ((string_length (str)) < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (string_length (str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (str) (0)) <> 0)) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> 0)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (str) (0)) <> 0)) ”
  &&  “ ((i + 1 ) <= (string_length (str))) ”
  &&  emp
).

Definition strlen_entail_wit_2_split_goal_1 :=
forall (str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> 0)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (str) (0)) <> 0))
.

Definition strlen_entail_wit_2_split_goal_2 :=
forall (str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> 0)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  ((i + 1 ) <= (string_length (str)))
.

Definition strlen_return_wit_1 :=
(
forall (str: (@list Z)) (s: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = 0)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  (store_string s str )
|--
  “ (i = (string_length (str))) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = 0)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  TT && emp 
|--
  “ (i = (string_length (str))) ”
  &&  emp
).

Definition strlen_return_wit_1_split_goal_1 :=
forall (str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = 0)) (PreH2 : (valid_string str )) (PreH3 : ((string_length (str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> 0))),
  (i = (string_length (str)))
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_strlen_safety_wit_1 : strlen_safety_wit_1.
Axiom proof_of_strlen_safety_wit_2 : strlen_safety_wit_2.
Axiom proof_of_strlen_safety_wit_3 : strlen_safety_wit_3.
Axiom proof_of_strlen_safety_wit_4 : strlen_safety_wit_4.
Axiom proof_of_strlen_entail_wit_1 : strlen_entail_wit_1.
Axiom proof_of_strlen_entail_wit_2 : strlen_entail_wit_2.
Axiom proof_of_strlen_return_wit_1 : strlen_return_wit_1.

End VC_Correct.
