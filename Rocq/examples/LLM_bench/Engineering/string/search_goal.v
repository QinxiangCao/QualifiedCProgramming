From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import search_c_program.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
From SimpleC.EE.LLM_bench.Engineering.string Require Import search_c_program_spec.
Import search_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac_scope.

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
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) <> c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memchr_safety_wit_4 :=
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

(*----- Function strchr -----*)

Definition strchr_safety_wit_1 :=
forall (str: (@list Z)) (s: Z) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strchr_safety_wit_2 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strchr_safety_wit_3 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strchr_safety_wit_4 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strchr_safety_wit_5 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = 0)) (PreH2 : (valid_string str )) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (str)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strchr_safety_wit_6 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c <> 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strchr_entail_wit_1 :=
(
forall (str: (@list Z)) (s: Z) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  (store_string s str )
|--
  “ (valid_string str ) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ ((string_length (str)) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (string_length (str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (str) (0)) <> c)) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (str) (0)) <> c)) ”
  &&  “ (0 <= (string_length (str))) ”
  &&  emp
).

Definition strchr_entail_wit_1_split_goal_1 :=
forall (str: (@list Z)) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (str) (0)) <> c))
.

Definition strchr_entail_wit_1_split_goal_2 :=
forall (str: (@list Z)) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  (0 <= (string_length (str)))
.

Definition strchr_entail_wit_2 :=
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (store_string s str )
|--
  “ (valid_string str ) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ ((string_length (str)) < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (string_length (str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (str) (0)) <> c)) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (str) (0)) <> c)) ”
  &&  “ ((i + 1 ) <= (string_length (str))) ”
  &&  emp
).

Definition strchr_entail_wit_2_split_goal_1 :=
forall (str: (@list Z)) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (str) (0)) <> c))
.

Definition strchr_entail_wit_2_split_goal_2 :=
forall (str: (@list Z)) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((i + 1 ) <= (string_length (str)))
.

Definition strchr_return_wit_1 :=
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c <> 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (store_string s str )
|--
  “ (strchr_result str c 0 s ) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c <> 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  TT && emp 
|--
  “ (strchr_result str c 0 s ) ”
  &&  emp
).

Definition strchr_return_wit_1_split_goal_1 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c <> 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (strchr_result str c 0 s )
.

Definition strchr_return_wit_2 :=
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c = 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (store_string s str )
|--
  “ (strchr_result str c (s + (i * sizeof(CHAR))) s ) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c = 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  TT && emp 
|--
  “ (strchr_result str 0 (s + (i * sizeof(CHAR))) s ) ”
  &&  emp
).

Definition strchr_return_wit_2_split_goal_1 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c = 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (strchr_result str 0 (s + (i * sizeof(CHAR))) s )
.

Definition strchr_return_wit_3 :=
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (store_string s str )
|--
  “ (strchr_result str c (s + (i * sizeof(CHAR))) s ) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  TT && emp 
|--
  “ (strchr_result str c (s + (i * sizeof(CHAR))) s ) ”
  &&  emp
).

Definition strchr_return_wit_3_split_goal_1 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (strchr_result str c (s + (i * sizeof(CHAR))) s )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_memchr_safety_wit_1 : memchr_safety_wit_1.
Axiom proof_of_memchr_safety_wit_2 : memchr_safety_wit_2.
Axiom proof_of_memchr_safety_wit_3 : memchr_safety_wit_3.
Axiom proof_of_memchr_safety_wit_4 : memchr_safety_wit_4.
Axiom proof_of_memchr_entail_wit_1 : memchr_entail_wit_1.
Axiom proof_of_memchr_entail_wit_2 : memchr_entail_wit_2.
Axiom proof_of_memchr_return_wit_1 : memchr_return_wit_1.
Axiom proof_of_memchr_return_wit_2 : memchr_return_wit_2.
Axiom proof_of_memchr_partial_solve_wit_1 : memchr_partial_solve_wit_1.
Axiom proof_of_strchr_safety_wit_1 : strchr_safety_wit_1.
Axiom proof_of_strchr_safety_wit_2 : strchr_safety_wit_2.
Axiom proof_of_strchr_safety_wit_3 : strchr_safety_wit_3.
Axiom proof_of_strchr_safety_wit_4 : strchr_safety_wit_4.
Axiom proof_of_strchr_safety_wit_5 : strchr_safety_wit_5.
Axiom proof_of_strchr_safety_wit_6 : strchr_safety_wit_6.
Axiom proof_of_strchr_entail_wit_1 : strchr_entail_wit_1.
Axiom proof_of_strchr_entail_wit_2 : strchr_entail_wit_2.
Axiom proof_of_strchr_return_wit_1 : strchr_return_wit_1.
Axiom proof_of_strchr_return_wit_2 : strchr_return_wit_2.
Axiom proof_of_strchr_return_wit_3 : strchr_return_wit_3.

End VC_Correct.
