From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function memchr -----*)

Definition memchr_safety_wit_1 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s n bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memchr_safety_wit_2 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) <> c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition memchr_safety_wit_3 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s n bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memchr_entail_wit_1 :=
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  (CharArray.full s n bytes )
|--
  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (bytes) (0)) <> c)) ”
  &&  (CharArray.full s n bytes )
) \/
(
forall (bytes: (@list Z)) (c: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (bytes) (0)) <> c)) ”
  &&  emp
).

Definition memchr_entail_wit_1_split_goal_1 :=
forall (bytes: (@list Z)) (c: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (bytes) (0)) <> c))
.

Definition memchr_entail_wit_2 :=
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) <> c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
|--
  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (bytes) (0)) <> c)) ”
  &&  (CharArray.full s n bytes )
) \/
(
forall (bytes: (@list Z)) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) <> c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (bytes) (0)) <> c)) ”
  &&  emp
).

Definition memchr_entail_wit_2_split_goal_1 :=
forall (bytes: (@list Z)) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) <> c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (bytes) (0)) <> c))
.

Definition memchr_return_wit_1 :=
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
|--
  “ (memchr_result bytes c n 0 s ) ”
  &&  (CharArray.full s n bytes )
) \/
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  TT && emp 
|--
  “ (memchr_result bytes c n 0 s ) ”
  &&  emp
).

Definition memchr_return_wit_1_split_goal_1 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (memchr_result bytes c n 0 s )
.

Definition memchr_return_wit_2 :=
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) = c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
|--
  “ (memchr_result bytes c n (s + (i * sizeof(CHAR))) s ) ”
  &&  (CharArray.full s n bytes )
) \/
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) = c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  TT && emp 
|--
  “ (memchr_result bytes c n (s + (i * sizeof(CHAR))) s ) ”
  &&  emp
).

Definition memchr_return_wit_2_split_goal_1 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) = c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (memchr_result bytes c n (s + (i * sizeof(CHAR))) s )
.

Definition memchr_partial_solve_wit_1 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
|--
  “ (i < n) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i bytes 0))
  **  (CharArray.missing_i s i 0 n bytes )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_memchr_safety_wit_1 : memchr_safety_wit_1.
Axiom proof_of_memchr_safety_wit_2 : memchr_safety_wit_2.
Axiom proof_of_memchr_safety_wit_3 : memchr_safety_wit_3.
Axiom proof_of_memchr_entail_wit_1 : memchr_entail_wit_1.
Axiom proof_of_memchr_entail_wit_2 : memchr_entail_wit_2.
Axiom proof_of_memchr_return_wit_1 : memchr_return_wit_1.
Axiom proof_of_memchr_return_wit_2 : memchr_return_wit_2.
Axiom proof_of_memchr_partial_solve_wit_1 : memchr_partial_solve_wit_1.

End VC_Correct.
