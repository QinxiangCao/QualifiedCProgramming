From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1125 Require Import monkey_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1125 Require Import monkey_c_program_spec.
Import monkey_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1125.monkey_lib.
Local Open Scope sac_scope.

(*----- Function is_prime_small -----*)

Definition is_prime_small_safety_wit_1 :=
forall (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 99)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition is_prime_small_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 99)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_prime_small_safety_wit_3 :=
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 99)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition is_prime_small_safety_wit_4 :=
forall (x: Z) (d: Z)  (PreH1 : (d < x)) (PreH2 : (2 <= x)) (PreH3 : (x <= 99)) (PreH4 : (2 <= d)) (PreH5 : (d <= x)) (PreH6 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((x <> (INT_MIN)) \/ (d <> (-1))) ”
  &&  “ (d <> 0) ”
.

Definition is_prime_small_safety_wit_5 :=
forall (x: Z) (d: Z)  (PreH1 : (d < x)) (PreH2 : (2 <= x)) (PreH3 : (x <= 99)) (PreH4 : (2 <= d)) (PreH5 : (d <= x)) (PreH6 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_prime_small_safety_wit_6 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : (d < x)) (PreH3 : (2 <= x)) (PreH4 : (x <= 99)) (PreH5 : (2 <= d)) (PreH6 : (d <= x)) (PreH7 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_prime_small_safety_wit_7 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= x)) (PreH4 : (x <= 99)) (PreH5 : (2 <= d)) (PreH6 : (d <= x)) (PreH7 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition is_prime_small_safety_wit_8 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= x)) (PreH4 : (x <= 99)) (PreH5 : (2 <= d)) (PreH6 : (d <= x)) (PreH7 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_prime_small_safety_wit_9 :=
forall (x: Z) (d: Z)  (PreH1 : (d >= x)) (PreH2 : (2 <= x)) (PreH3 : (x <= 99)) (PreH4 : (2 <= d)) (PreH5 : (d <= x)) (PreH6 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "d" ) )) # Int  |-> d)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_prime_small_entail_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 99)),
  TT && emp 
|--
  “ (2 <= x) ”
  &&  “ (x <= 99) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= x) ”
  &&  “ forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < 2)) -> (x <> (k * q ))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 99)),
  TT && emp 
|--
  “ forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < 2)) -> (x <> (k * q ))) ”
  &&  emp
).

Definition is_prime_small_entail_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 99)),
  forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < 2)) -> (x <> (k * q )))
.

Definition is_prime_small_entail_wit_2 :=
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= x)) (PreH4 : (x <= 99)) (PreH5 : (2 <= d)) (PreH6 : (d <= x)) (PreH7 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  TT && emp 
|--
  “ (2 <= x) ”
  &&  “ (x <= 99) ”
  &&  “ (2 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= x) ”
  &&  “ forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < (d + 1 ))) -> (x <> (k * q ))) ”
  &&  emp
) \/
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= x)) (PreH4 : (x <= 99)) (PreH5 : (2 <= d)) (PreH6 : (d <= x)) (PreH7 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  TT && emp 
|--
  “ forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < (d + 1 ))) -> (x <> (k * q ))) ”
  &&  emp
).

Definition is_prime_small_entail_wit_2_split_goal_1 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) <> 0)) (PreH2 : (d < x)) (PreH3 : (2 <= x)) (PreH4 : (x <= 99)) (PreH5 : (2 <= d)) (PreH6 : (d <= x)) (PreH7 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < (d + 1 ))) -> (x <> (k * q )))
.

Definition is_prime_small_return_wit_1 :=
(
forall (x: Z) (d: Z)  (PreH1 : (d >= x)) (PreH2 : (2 <= x)) (PreH3 : (x <= 99)) (PreH4 : (2 <= d)) (PreH5 : (d <= x)) (PreH6 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (MonkeyPrime x ) ”
  &&  emp
) \/
(
forall (x: Z) (d: Z)  (PreH1 : (d >= x)) (PreH2 : (2 <= x)) (PreH3 : (x <= 99)) (PreH4 : (2 <= d)) (PreH5 : (d <= x)) (PreH6 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  TT && emp 
|--
  “ (MonkeyPrime x ) ”
  &&  emp
).

Definition is_prime_small_return_wit_1_split_goal_1 :=
forall (x: Z) (d: Z)  (PreH1 : (d >= x)) (PreH2 : (2 <= x)) (PreH3 : (x <= 99)) (PreH4 : (2 <= d)) (PreH5 : (d <= x)) (PreH6 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  (MonkeyPrime x )
.

Definition is_prime_small_return_wit_2 :=
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : (d < x)) (PreH3 : (2 <= x)) (PreH4 : (x <= 99)) (PreH5 : (2 <= d)) (PreH6 : (d <= x)) (PreH7 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((MonkeyPrime x )) ”
  &&  emp
) \/
(
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : (d < x)) (PreH3 : (2 <= x)) (PreH4 : (x <= 99)) (PreH5 : (2 <= d)) (PreH6 : (d <= x)) (PreH7 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  TT && emp 
|--
  “ ~((MonkeyPrime x )) ”
  &&  emp
).

Definition is_prime_small_return_wit_2_split_goal_1 :=
forall (x: Z) (d: Z)  (PreH1 : ((x % ( d ) ) = 0)) (PreH2 : (d < x)) (PreH3 : (2 <= x)) (PreH4 : (x <= 99)) (PreH5 : (2 <= d)) (PreH6 : (d <= x)) (PreH7 : forall (q : Z), forall (k : Z), (((2 <= q) /\ (q < d)) -> (x <> (k * q )))),
  ~((MonkeyPrime x ))
.

Definition is_prime_small_return_wit_3 :=
(
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 99)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((MonkeyPrime x )) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 99)),
  TT && emp 
|--
  “ ~((MonkeyPrime x )) ”
  &&  emp
).

Definition is_prime_small_return_wit_3_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 2)) (PreH2 : (0 <= x)) (PreH3 : (x <= 99)),
  ~((MonkeyPrime x ))
.

(*----- Function lucky_word -----*)

Definition lucky_word_safety_wit_1 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  (IntArray.full letters n word )
  **  (IntArray.undef_full freq 26 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucky_word_safety_wit_2 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (written: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH5 : (0 <= i)) (PreH6 : (i <= 26)) (PreH7 : (((@Zlength Z) (written)) = i)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full letters n word )
  **  (IntArray.seg freq 0 i written )
  **  (IntArray.undef_seg freq i 26 )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition lucky_word_safety_wit_3 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full letters n word )
  **  (IntArray.seg freq 0 i written )
  **  (IntArray.undef_seg freq i 26 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucky_word_safety_wit_4 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  (IntArray.seg freq 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg freq (i + 1 ) 26 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full letters n word )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition lucky_word_safety_wit_5 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  (IntArray.seg freq 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg freq (i + 1 ) 26 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full letters n word )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lucky_word_safety_wit_6 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full letters n word )
  **  (IntArray.seg freq 0 i written )
  **  (IntArray.undef_seg freq i 26 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucky_word_safety_wit_7 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full letters n word )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full freq 26 counts )
|--
  “ (((Znth i word 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i word 0) - 97 )) ”
) \/
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full letters n word )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full freq 26 counts )
|--
  “ (((Znth i word 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i word 0) - 97 )) ”
).

Definition lucky_word_safety_wit_7_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full letters n word )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full freq 26 counts )
|--
  “ (((Znth i word 0) - 97 ) <= INT_MAX) ”
.

Definition lucky_word_safety_wit_7_split_goal_2 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full letters n word )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full freq 26 counts )
|--
  “ ((INT_MIN) <= ((Znth i word 0) - 97 )) ”
.

Definition lucky_word_safety_wit_8 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full letters n word )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full freq 26 counts )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition lucky_word_safety_wit_9 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full freq 26 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full letters n word )
|--
  “ (((Znth c counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c counts 0) + 1 )) ”
.

Definition lucky_word_safety_wit_10 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full freq 26 counts )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full letters n word )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lucky_word_safety_wit_11 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full freq 26 ((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full letters n word )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition lucky_word_safety_wit_12 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full freq 26 ((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (IntArray.full letters n word )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lucky_word_safety_wit_13 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  ((( &( "maximum" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucky_word_safety_wit_14 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  ((( &( "minimum" ) )) # Int  |->_)
  **  ((( &( "maximum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition lucky_word_safety_wit_15 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  ((( &( "minimum" ) )) # Int  |-> 100)
  **  ((( &( "maximum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucky_word_safety_wit_16 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH7 : (0 <= i)) (PreH8 : (i <= 26)) (PreH9 : (0 <= maximum)) (PreH10 : (maximum <= n)) (PreH11 : (1 <= minimum)) (PreH12 : (minimum <= 100)) (PreH13 : (FrequencyExtrema counts i maximum minimum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition lucky_word_safety_wit_17 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= 26)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= n)) (PreH12 : (1 <= minimum)) (PreH13 : (minimum <= 100)) (PreH14 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucky_word_safety_wit_18 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "minimum" ) )) # Int  |-> (Znth i counts 0))
  **  (IntArray.full letters n word )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition lucky_word_safety_wit_19 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "minimum" ) )) # Int  |-> (Znth i counts 0))
  **  (IntArray.full letters n word )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lucky_word_safety_wit_20 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> (Znth i counts 0))
  **  (IntArray.full letters n word )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition lucky_word_safety_wit_21 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> (Znth i counts 0))
  **  (IntArray.full letters n word )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lucky_word_safety_wit_22 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition lucky_word_safety_wit_23 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lucky_word_safety_wit_24 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition lucky_word_safety_wit_25 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lucky_word_safety_wit_26 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) <= 0)) (PreH2 : (i < 26)) (PreH3 : (1 <= n)) (PreH4 : (n <= 99)) (PreH5 : (((@Zlength Z) (word)) = n)) (PreH6 : (((@Zlength Z) (counts)) = 26)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= n)) (PreH13 : (1 <= minimum)) (PreH14 : (minimum <= 100)) (PreH15 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition lucky_word_safety_wit_27 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) <= 0)) (PreH2 : (i < 26)) (PreH3 : (1 <= n)) (PreH4 : (n <= 99)) (PreH5 : (((@Zlength Z) (word)) = n)) (PreH6 : (((@Zlength Z) (counts)) = 26)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= n)) (PreH13 : (1 <= minimum)) (PreH14 : (minimum <= 100)) (PreH15 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  ((( &( "count" ) )) # Int  |-> (Znth i counts 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lucky_word_safety_wit_28 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : (i >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= 26)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= n)) (PreH12 : (1 <= minimum)) (PreH13 : (minimum <= 100)) (PreH14 : (FrequencyExtrema counts i maximum minimum )),
  ((( &( "difference" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ ((maximum - minimum ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (maximum - minimum )) ”
.

Definition lucky_word_safety_wit_29 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (MonkeyPrime (maximum - minimum ) )) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval = 0)),
  ((( &( "difference" ) )) # Int  |-> (maximum - minimum ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ False ”
.

Definition lucky_word_safety_wit_30 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((MonkeyPrime (maximum - minimum ) ))) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval <> 0)),
  ((( &( "difference" ) )) # Int  |-> (maximum - minimum ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ False ”
.

Definition lucky_word_safety_wit_31 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((MonkeyPrime (maximum - minimum ) ))) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval = 0)),
  ((( &( "difference" ) )) # Int  |-> (maximum - minimum ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lucky_word_entail_wit_1 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))),
  (IntArray.full letters n word )
  **  (IntArray.undef_full freq 26 )
|--
  EX (written: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (((@Zlength Z) (written)) = 0) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> (((@Znth Z) (j) (written) (0)) = 0)) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.seg freq 0 0 written )
  **  (IntArray.undef_seg freq 0 26 )
) \/
(
forall (word: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> (((@Znth Z) (j) ((@nil Z)) (0)) = 0)) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition lucky_word_entail_wit_1_split_goal_1 :=
forall (word: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))),
  forall (j : Z), (((0 <= j) /\ (j < 0)) -> (((@Znth Z) (j) ((@nil Z)) (0)) = 0))
.

Definition lucky_word_entail_wit_1_split_goal_2 :=
forall (word: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition lucky_word_entail_wit_2 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  (IntArray.seg freq 0 (i + 1 ) ((@app Z) (written) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg freq (i + 1 ) 26 )
  **  (IntArray.full letters n word )
|--
  EX (written_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 26) ”
  &&  “ (((@Zlength Z) (written_2)) = (i + 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (((@Znth Z) (j) (written_2) (0)) = 0)) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.seg freq 0 (i + 1 ) written_2 )
  **  (IntArray.undef_seg freq (i + 1 ) 26 )
) \/
(
forall (word: (@list Z)) (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (((@Znth Z) (j) (((@app Z) (written) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) ”
  &&  “ (((@Zlength Z) (((@app Z) (written) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition lucky_word_entail_wit_2_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> (((@Znth Z) (j) (((@app Z) (written) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))
.

Definition lucky_word_entail_wit_2_split_goal_2 :=
forall (word: (@list Z)) (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  (((@Zlength Z) (((@app Z) (written) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition lucky_word_entail_wit_3 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  (IntArray.full letters n word )
  **  (IntArray.seg freq 0 i written )
  **  (IntArray.undef_seg freq i 26 )
|--
  EX (counts: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (0) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= 0))) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
) \/
(
forall (word: (@list Z)) (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (written) (0)) = (LetterCount (((@sublist Z) (0) (0) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (written) (0)))) /\ (((@Znth Z) (j) (written) (0)) <= 0))) ”
  &&  emp
).

Definition lucky_word_entail_wit_3_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (written) (0)) = (LetterCount (((@sublist Z) (0) (0) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (written) (0)))) /\ (((@Znth Z) (j) (written) (0)) <= 0)))
.

Definition lucky_word_entail_wit_4 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((Znth i word 0) - 97 ) = (((@Znth Z) (i) (word) (0)) - 97 )) ”
  &&  “ (0 <= ((Znth i word 0) - 97 )) ”
  &&  “ (((Znth i word 0) - 97 ) < 26) ”
  &&  “ (0 <= ((@Znth Z) (((Znth i word 0) - 97 )) (counts_2) (0))) ”
  &&  “ (((@Znth Z) (((Znth i word 0) - 97 )) (counts_2) (0)) <= i) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts_2) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts_2) (0)))) /\ (((@Znth Z) (j) (counts_2) (0)) <= i))) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  TT && emp 
|--
  “ (((@Znth Z) (((Znth i word 0) - 97 )) (counts) (0)) <= i) ”
  &&  “ (0 <= ((@Znth Z) (((Znth i word 0) - 97 )) (counts) (0))) ”
  &&  “ (((Znth i word 0) - 97 ) < 26) ”
  &&  “ (0 <= ((Znth i word 0) - 97 )) ”
  &&  emp
).

Definition lucky_word_entail_wit_4_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (((@Znth Z) (((Znth i word 0) - 97 )) (counts) (0)) <= i)
.

Definition lucky_word_entail_wit_4_split_goal_2 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (0 <= ((@Znth Z) (((Znth i word 0) - 97 )) (counts) (0)))
.

Definition lucky_word_entail_wit_4_split_goal_3 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (((Znth i word 0) - 97 ) < 26)
.

Definition lucky_word_entail_wit_4_split_goal_4 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (0 <= ((Znth i word 0) - 97 ))
.

Definition lucky_word_entail_wit_5 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full freq 26 ((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts)) )
  **  (IntArray.full letters n word )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts_2) (0)) = (LetterCount (((@sublist Z) (0) ((i + 1 )) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts_2) (0)))) /\ (((@Znth Z) (j) (counts_2) (0)) <= (i + 1 )))) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts))) (0)) = (LetterCount (((@sublist Z) (0) ((i + 1 )) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts))) (0)))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts))) (0)) <= (i + 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts)))) = 26) ”
  &&  emp
).

Definition lucky_word_entail_wit_5_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts))) (0)) = (LetterCount (((@sublist Z) (0) ((i + 1 )) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts))) (0)))) /\ (((@Znth Z) (j) (((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts))) (0)) <= (i + 1 ))))
.

Definition lucky_word_entail_wit_5_split_goal_2 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (((@Zlength Z) (((@replace_Znth Z) (c) (((Znth c counts 0) + 1 )) (counts)))) = 26)
.

Definition lucky_word_entail_wit_6 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts_2) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts_2) (0)))) /\ (((@Znth Z) (j) (counts_2) (0)) <= n))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (1 <= 100) ”
  &&  “ (100 <= 100) ”
  &&  “ (FrequencyExtrema counts_2 0 0 100 ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  TT && emp 
|--
  “ (FrequencyExtrema counts 0 0 100 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n))) ”
  &&  emp
).

Definition lucky_word_entail_wit_6_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (FrequencyExtrema counts 0 0 100 )
.

Definition lucky_word_entail_wit_6_split_goal_2 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))
.

Definition lucky_word_entail_wit_7_1 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  (IntArray.full letters n word )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts_2) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts_2) (0)))) /\ (((@Znth Z) (j) (counts_2) (0)) <= n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 26) ”
  &&  “ (0 <= (Znth i counts 0)) ”
  &&  “ ((Znth i counts 0) <= n) ”
  &&  “ (1 <= (Znth i counts 0)) ”
  &&  “ ((Znth i counts 0) <= 100) ”
  &&  “ (FrequencyExtrema counts_2 (i + 1 ) (Znth i counts 0) (Znth i counts 0) ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  TT && emp 
|--
  “ (FrequencyExtrema counts (i + 1 ) (Znth i counts 0) (Znth i counts 0) ) ”
  &&  “ ((Znth i counts 0) <= n) ”
  &&  emp
).

Definition lucky_word_entail_wit_7_1_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (FrequencyExtrema counts (i + 1 ) (Znth i counts 0) (Znth i counts 0) )
.

Definition lucky_word_entail_wit_7_1_split_goal_2 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  ((Znth i counts 0) <= n)
.

Definition lucky_word_entail_wit_7_2 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  (IntArray.full letters n word )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts_2) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts_2) (0)))) /\ (((@Znth Z) (j) (counts_2) (0)) <= n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 26) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= n) ”
  &&  “ (1 <= (Znth i counts 0)) ”
  &&  “ ((Znth i counts 0) <= 100) ”
  &&  “ (FrequencyExtrema counts_2 (i + 1 ) maximum (Znth i counts 0) ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  TT && emp 
|--
  “ (FrequencyExtrema counts (i + 1 ) maximum (Znth i counts 0) ) ”
  &&  emp
).

Definition lucky_word_entail_wit_7_2_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) < minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (FrequencyExtrema counts (i + 1 ) maximum (Znth i counts 0) )
.

Definition lucky_word_entail_wit_7_3 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  (IntArray.full letters n word )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts_2) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts_2) (0)))) /\ (((@Znth Z) (j) (counts_2) (0)) <= n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 26) ”
  &&  “ (0 <= (Znth i counts 0)) ”
  &&  “ ((Znth i counts 0) <= n) ”
  &&  “ (1 <= minimum) ”
  &&  “ (minimum <= 100) ”
  &&  “ (FrequencyExtrema counts_2 (i + 1 ) (Znth i counts 0) minimum ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  TT && emp 
|--
  “ (FrequencyExtrema counts (i + 1 ) (Znth i counts 0) minimum ) ”
  &&  “ ((Znth i counts 0) <= n) ”
  &&  emp
).

Definition lucky_word_entail_wit_7_3_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (FrequencyExtrema counts (i + 1 ) (Znth i counts 0) minimum )
.

Definition lucky_word_entail_wit_7_3_split_goal_2 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) > maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  ((Znth i counts 0) <= n)
.

Definition lucky_word_entail_wit_7_4 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  (IntArray.full letters n word )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts_2) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts_2) (0)))) /\ (((@Znth Z) (j) (counts_2) (0)) <= n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 26) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= n) ”
  &&  “ (1 <= minimum) ”
  &&  “ (minimum <= 100) ”
  &&  “ (FrequencyExtrema counts_2 (i + 1 ) maximum minimum ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  TT && emp 
|--
  “ (FrequencyExtrema counts (i + 1 ) maximum minimum ) ”
  &&  emp
).

Definition lucky_word_entail_wit_7_4_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) >= minimum)) (PreH2 : ((Znth i counts 0) <= maximum)) (PreH3 : ((Znth i counts 0) > 0)) (PreH4 : (i < 26)) (PreH5 : (1 <= n)) (PreH6 : (n <= 99)) (PreH7 : (((@Zlength Z) (word)) = n)) (PreH8 : (((@Zlength Z) (counts)) = 26)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= 26)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= n)) (PreH15 : (1 <= minimum)) (PreH16 : (minimum <= 100)) (PreH17 : (FrequencyExtrema counts i maximum minimum )),
  (FrequencyExtrema counts (i + 1 ) maximum minimum )
.

Definition lucky_word_entail_wit_7_5 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) <= 0)) (PreH2 : (i < 26)) (PreH3 : (1 <= n)) (PreH4 : (n <= 99)) (PreH5 : (((@Zlength Z) (word)) = n)) (PreH6 : (((@Zlength Z) (counts)) = 26)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= n)) (PreH13 : (1 <= minimum)) (PreH14 : (minimum <= 100)) (PreH15 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full freq 26 counts )
  **  (IntArray.full letters n word )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts_2)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts_2) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts_2) (0)))) /\ (((@Znth Z) (j) (counts_2) (0)) <= n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 26) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= n) ”
  &&  “ (1 <= minimum) ”
  &&  “ (minimum <= 100) ”
  &&  “ (FrequencyExtrema counts_2 (i + 1 ) maximum minimum ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) <= 0)) (PreH2 : (i < 26)) (PreH3 : (1 <= n)) (PreH4 : (n <= 99)) (PreH5 : (((@Zlength Z) (word)) = n)) (PreH6 : (((@Zlength Z) (counts)) = 26)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= n)) (PreH13 : (1 <= minimum)) (PreH14 : (minimum <= 100)) (PreH15 : (FrequencyExtrema counts i maximum minimum )),
  TT && emp 
|--
  “ (FrequencyExtrema counts (i + 1 ) maximum minimum ) ”
  &&  emp
).

Definition lucky_word_entail_wit_7_5_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : ((Znth i counts 0) <= 0)) (PreH2 : (i < 26)) (PreH3 : (1 <= n)) (PreH4 : (n <= 99)) (PreH5 : (((@Zlength Z) (word)) = n)) (PreH6 : (((@Zlength Z) (counts)) = 26)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= n)) (PreH13 : (1 <= minimum)) (PreH14 : (minimum <= 100)) (PreH15 : (FrequencyExtrema counts i maximum minimum )),
  (FrequencyExtrema counts (i + 1 ) maximum minimum )
.

Definition lucky_word_entail_wit_8_1 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (MonkeyPrime (maximum - minimum ) )) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval = 0)),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (retval = 0) ”
  &&  “ ~((MonkeyPrime (maximum - minimum ) )) ”
  &&  “ (i >= 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 26) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= n) ”
  &&  “ (1 <= minimum) ”
  &&  “ (minimum <= 100) ”
  &&  “ (FrequencyExtrema counts i maximum minimum ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
.

Definition lucky_word_entail_wit_8_2 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((MonkeyPrime (maximum - minimum ) ))) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval = 0)),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (retval = 0) ”
  &&  “ ~((MonkeyPrime (maximum - minimum ) )) ”
  &&  “ (i >= 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 26) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= n) ”
  &&  “ (1 <= minimum) ”
  &&  “ (minimum <= 100) ”
  &&  “ (FrequencyExtrema counts i maximum minimum ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
.

Definition lucky_word_entail_wit_9_1 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (MonkeyPrime (maximum - minimum ) )) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval <> 0)),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (retval = 1) ”
  &&  “ (MonkeyPrime (maximum - minimum ) ) ”
  &&  “ (i >= 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 26) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= n) ”
  &&  “ (1 <= minimum) ”
  &&  “ (minimum <= 100) ”
  &&  “ (FrequencyExtrema counts i maximum minimum ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
.

Definition lucky_word_entail_wit_9_2 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((MonkeyPrime (maximum - minimum ) ))) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval <> 0)),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (retval = 1) ”
  &&  “ (MonkeyPrime (maximum - minimum ) ) ”
  &&  “ (i >= 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 26) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= n) ”
  &&  “ (1 <= minimum) ”
  &&  “ (minimum <= 100) ”
  &&  “ (FrequencyExtrema counts i maximum minimum ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
.

Definition lucky_word_return_wit_1 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((MonkeyPrime (maximum - minimum ) ))) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval = 0)),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (LuckyWordSpec word 0 ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((MonkeyPrime (maximum - minimum ) ))) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval = 0)),
  TT && emp 
|--
  “ (LuckyWordSpec word 0 ) ”
  &&  emp
).

Definition lucky_word_return_wit_1_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : ~((MonkeyPrime (maximum - minimum ) ))) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval = 0)),
  (LuckyWordSpec word 0 )
.

Definition lucky_word_return_wit_2 :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (MonkeyPrime (maximum - minimum ) )) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval <> 0)),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (LuckyWordSpec word (maximum - minimum ) ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts_2 )
) \/
(
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (MonkeyPrime (maximum - minimum ) )) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval <> 0)),
  TT && emp 
|--
  “ (LuckyWordSpec word (maximum - minimum ) ) ”
  &&  emp
).

Definition lucky_word_return_wit_2_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (MonkeyPrime (maximum - minimum ) )) (PreH3 : (i >= 26)) (PreH4 : (1 <= n)) (PreH5 : (n <= 99)) (PreH6 : (((@Zlength Z) (word)) = n)) (PreH7 : (((@Zlength Z) (counts)) = 26)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= 26)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= n)) (PreH14 : (1 <= minimum)) (PreH15 : (minimum <= 100)) (PreH16 : (FrequencyExtrema counts i maximum minimum )) (PreH17 : (retval <> 0)),
  (LuckyWordSpec word (maximum - minimum ) )
.

Definition lucky_word_partial_solve_wit_1 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (written: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= 26)) (PreH8 : (((@Zlength Z) (written)) = i)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0))),
  (IntArray.full letters n word )
  **  (IntArray.seg freq 0 i written )
  **  (IntArray.undef_seg freq i 26 )
|--
  “ (i < 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 26) ”
  &&  “ (((@Zlength Z) (written)) = i) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> (((@Znth Z) (j) (written) (0)) = 0)) ”
  &&  (((freq + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg freq (i + 1 ) 26 )
  **  (IntArray.full letters n word )
  **  (IntArray.seg freq 0 i written )
.

Definition lucky_word_partial_solve_wit_2 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i))) ”
  &&  (((letters + (i * sizeof(INT)))) # Int  |-> (Znth i word 0))
  **  (IntArray.missing_i letters i 0 n word )
  **  (IntArray.full freq 26 counts )
.

Definition lucky_word_partial_solve_wit_3 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (((@Znth Z) (i) (word) (0)) - 97 )) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (0 <= ((@Znth Z) (c) (counts) (0))) ”
  &&  “ (((@Znth Z) (c) (counts) (0)) <= i) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i))) ”
  &&  (((freq + (c * sizeof(INT)))) # Int  |-> (Znth c counts 0))
  **  (IntArray.missing_i freq c 0 26 counts )
  **  (IntArray.full letters n word )
.

Definition lucky_word_partial_solve_wit_4 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (c: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 99)) (PreH3 : (((@Zlength Z) (word)) = n)) (PreH4 : (((@Zlength Z) (counts)) = 26)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i < n)) (PreH8 : (c = (((@Znth Z) (i) (word) (0)) - 97 ))) (PreH9 : (0 <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= ((@Znth Z) (c) (counts) (0)))) (PreH12 : (((@Znth Z) (c) (counts) (0)) <= i)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i)))),
  (IntArray.full freq 26 counts )
  **  (IntArray.full letters n word )
|--
  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (((@Znth Z) (i) (word) (0)) - 97 )) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 26) ”
  &&  “ (0 <= ((@Znth Z) (c) (counts) (0))) ”
  &&  “ (((@Znth Z) (c) (counts) (0)) <= i) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (((@sublist Z) (0) (i) (word))) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= i))) ”
  &&  (((freq + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i freq c 0 26 counts )
  **  (IntArray.full letters n word )
.

Definition lucky_word_partial_solve_wit_5 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : (i < 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= 26)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= n)) (PreH12 : (1 <= minimum)) (PreH13 : (minimum <= 100)) (PreH14 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (i < 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 26) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= n) ”
  &&  “ (1 <= minimum) ”
  &&  “ (minimum <= 100) ”
  &&  “ (FrequencyExtrema counts i maximum minimum ) ”
  &&  (((freq + (i * sizeof(INT)))) # Int  |-> (Znth i counts 0))
  **  (IntArray.missing_i freq i 0 26 counts )
  **  (IntArray.full letters n word )
.

Definition lucky_word_partial_solve_wit_6_pure :=
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : (i >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= 26)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= n)) (PreH12 : (1 <= minimum)) (PreH13 : (minimum <= 100)) (PreH14 : (FrequencyExtrema counts i maximum minimum )),
  ((( &( "difference" ) )) # Int  |-> (maximum - minimum ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (0 <= (maximum - minimum )) ”
) \/
(
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (maximum <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((maximum - minimum ) <= INT_MAX)) (PreH6 : (minimum >= INT_MIN)) (PreH7 : (maximum >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((maximum - minimum ) >= INT_MIN)) (PreH11 : (i >= 26)) (PreH12 : (1 <= n)) (PreH13 : (n <= 99)) (PreH14 : (((@Zlength Z) (word)) = n)) (PreH15 : (((@Zlength Z) (counts)) = 26)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH18 : (0 <= i)) (PreH19 : (i <= 26)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= n)) (PreH22 : (1 <= minimum)) (PreH23 : (minimum <= 100)) (PreH24 : (FrequencyExtrema counts i maximum minimum )),
  ((( &( "difference" ) )) # Int  |-> (maximum - minimum ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (0 <= (maximum - minimum )) ”
).

Definition lucky_word_partial_solve_wit_6_pure_split_goal_1 :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : (minimum <= INT_MAX)) (PreH2 : (maximum <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((maximum - minimum ) <= INT_MAX)) (PreH6 : (minimum >= INT_MIN)) (PreH7 : (maximum >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((maximum - minimum ) >= INT_MIN)) (PreH11 : (i >= 26)) (PreH12 : (1 <= n)) (PreH13 : (n <= 99)) (PreH14 : (((@Zlength Z) (word)) = n)) (PreH15 : (((@Zlength Z) (counts)) = 26)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH18 : (0 <= i)) (PreH19 : (i <= 26)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= n)) (PreH22 : (1 <= minimum)) (PreH23 : (minimum <= 100)) (PreH24 : (FrequencyExtrema counts i maximum minimum )),
  ((( &( "difference" ) )) # Int  |-> (maximum - minimum ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "letters" ) )) # Ptr  |-> letters)
  **  ((( &( "freq" ) )) # Ptr  |-> freq)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "minimum" ) )) # Int  |-> minimum)
  **  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (0 <= (maximum - minimum )) ”
.

Definition lucky_word_partial_solve_wit_6_aux :=
forall (word: (@list Z)) (n: Z) (letters: Z) (freq: Z) (counts: (@list Z)) (i: Z) (maximum: Z) (minimum: Z)  (PreH1 : (i >= 26)) (PreH2 : (1 <= n)) (PreH3 : (n <= 99)) (PreH4 : (((@Zlength Z) (word)) = n)) (PreH5 : (((@Zlength Z) (counts)) = 26)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n)))) (PreH8 : (0 <= i)) (PreH9 : (i <= 26)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= n)) (PreH12 : (1 <= minimum)) (PreH13 : (minimum <= 100)) (PreH14 : (FrequencyExtrema counts i maximum minimum )),
  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
|--
  “ (0 <= (maximum - minimum )) ”
  &&  “ ((maximum - minimum ) <= 99) ”
  &&  “ (i >= 26) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 99) ”
  &&  “ (((@Zlength Z) (word)) = n) ”
  &&  “ (((@Zlength Z) (counts)) = 26) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((97 <= ((@Znth Z) (j) (word) (0))) /\ (((@Znth Z) (j) (word) (0)) <= 122))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 26)) -> (((((@Znth Z) (j) (counts) (0)) = (LetterCount (word) ((j + 97 )))) /\ (0 <= ((@Znth Z) (j) (counts) (0)))) /\ (((@Znth Z) (j) (counts) (0)) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 26) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= n) ”
  &&  “ (1 <= minimum) ”
  &&  “ (minimum <= 100) ”
  &&  “ (FrequencyExtrema counts i maximum minimum ) ”
  &&  (IntArray.full letters n word )
  **  (IntArray.full freq 26 counts )
.

Definition lucky_word_partial_solve_wit_6 := lucky_word_partial_solve_wit_6_pure -> lucky_word_partial_solve_wit_6_aux.

Module Type VC_Correct.


Axiom proof_of_is_prime_small_safety_wit_1 : is_prime_small_safety_wit_1.
Axiom proof_of_is_prime_small_safety_wit_2 : is_prime_small_safety_wit_2.
Axiom proof_of_is_prime_small_safety_wit_3 : is_prime_small_safety_wit_3.
Axiom proof_of_is_prime_small_safety_wit_4 : is_prime_small_safety_wit_4.
Axiom proof_of_is_prime_small_safety_wit_5 : is_prime_small_safety_wit_5.
Axiom proof_of_is_prime_small_safety_wit_6 : is_prime_small_safety_wit_6.
Axiom proof_of_is_prime_small_safety_wit_7 : is_prime_small_safety_wit_7.
Axiom proof_of_is_prime_small_safety_wit_8 : is_prime_small_safety_wit_8.
Axiom proof_of_is_prime_small_safety_wit_9 : is_prime_small_safety_wit_9.
Axiom proof_of_is_prime_small_entail_wit_1 : is_prime_small_entail_wit_1.
Axiom proof_of_is_prime_small_entail_wit_2 : is_prime_small_entail_wit_2.
Axiom proof_of_is_prime_small_return_wit_1 : is_prime_small_return_wit_1.
Axiom proof_of_is_prime_small_return_wit_2 : is_prime_small_return_wit_2.
Axiom proof_of_is_prime_small_return_wit_3 : is_prime_small_return_wit_3.
Axiom proof_of_lucky_word_safety_wit_1 : lucky_word_safety_wit_1.
Axiom proof_of_lucky_word_safety_wit_2 : lucky_word_safety_wit_2.
Axiom proof_of_lucky_word_safety_wit_3 : lucky_word_safety_wit_3.
Axiom proof_of_lucky_word_safety_wit_4 : lucky_word_safety_wit_4.
Axiom proof_of_lucky_word_safety_wit_5 : lucky_word_safety_wit_5.
Axiom proof_of_lucky_word_safety_wit_6 : lucky_word_safety_wit_6.
Axiom proof_of_lucky_word_safety_wit_7 : lucky_word_safety_wit_7.
Axiom proof_of_lucky_word_safety_wit_8 : lucky_word_safety_wit_8.
Axiom proof_of_lucky_word_safety_wit_9 : lucky_word_safety_wit_9.
Axiom proof_of_lucky_word_safety_wit_10 : lucky_word_safety_wit_10.
Axiom proof_of_lucky_word_safety_wit_11 : lucky_word_safety_wit_11.
Axiom proof_of_lucky_word_safety_wit_12 : lucky_word_safety_wit_12.
Axiom proof_of_lucky_word_safety_wit_13 : lucky_word_safety_wit_13.
Axiom proof_of_lucky_word_safety_wit_14 : lucky_word_safety_wit_14.
Axiom proof_of_lucky_word_safety_wit_15 : lucky_word_safety_wit_15.
Axiom proof_of_lucky_word_safety_wit_16 : lucky_word_safety_wit_16.
Axiom proof_of_lucky_word_safety_wit_17 : lucky_word_safety_wit_17.
Axiom proof_of_lucky_word_safety_wit_18 : lucky_word_safety_wit_18.
Axiom proof_of_lucky_word_safety_wit_19 : lucky_word_safety_wit_19.
Axiom proof_of_lucky_word_safety_wit_20 : lucky_word_safety_wit_20.
Axiom proof_of_lucky_word_safety_wit_21 : lucky_word_safety_wit_21.
Axiom proof_of_lucky_word_safety_wit_22 : lucky_word_safety_wit_22.
Axiom proof_of_lucky_word_safety_wit_23 : lucky_word_safety_wit_23.
Axiom proof_of_lucky_word_safety_wit_24 : lucky_word_safety_wit_24.
Axiom proof_of_lucky_word_safety_wit_25 : lucky_word_safety_wit_25.
Axiom proof_of_lucky_word_safety_wit_26 : lucky_word_safety_wit_26.
Axiom proof_of_lucky_word_safety_wit_27 : lucky_word_safety_wit_27.
Axiom proof_of_lucky_word_safety_wit_28 : lucky_word_safety_wit_28.
Axiom proof_of_lucky_word_safety_wit_29 : lucky_word_safety_wit_29.
Axiom proof_of_lucky_word_safety_wit_30 : lucky_word_safety_wit_30.
Axiom proof_of_lucky_word_safety_wit_31 : lucky_word_safety_wit_31.
Axiom proof_of_lucky_word_entail_wit_1 : lucky_word_entail_wit_1.
Axiom proof_of_lucky_word_entail_wit_2 : lucky_word_entail_wit_2.
Axiom proof_of_lucky_word_entail_wit_3 : lucky_word_entail_wit_3.
Axiom proof_of_lucky_word_entail_wit_4 : lucky_word_entail_wit_4.
Axiom proof_of_lucky_word_entail_wit_5 : lucky_word_entail_wit_5.
Axiom proof_of_lucky_word_entail_wit_6 : lucky_word_entail_wit_6.
Axiom proof_of_lucky_word_entail_wit_7_1 : lucky_word_entail_wit_7_1.
Axiom proof_of_lucky_word_entail_wit_7_2 : lucky_word_entail_wit_7_2.
Axiom proof_of_lucky_word_entail_wit_7_3 : lucky_word_entail_wit_7_3.
Axiom proof_of_lucky_word_entail_wit_7_4 : lucky_word_entail_wit_7_4.
Axiom proof_of_lucky_word_entail_wit_7_5 : lucky_word_entail_wit_7_5.
Axiom proof_of_lucky_word_entail_wit_8_1 : lucky_word_entail_wit_8_1.
Axiom proof_of_lucky_word_entail_wit_8_2 : lucky_word_entail_wit_8_2.
Axiom proof_of_lucky_word_entail_wit_9_1 : lucky_word_entail_wit_9_1.
Axiom proof_of_lucky_word_entail_wit_9_2 : lucky_word_entail_wit_9_2.
Axiom proof_of_lucky_word_return_wit_1 : lucky_word_return_wit_1.
Axiom proof_of_lucky_word_return_wit_2 : lucky_word_return_wit_2.
Axiom proof_of_lucky_word_partial_solve_wit_1 : lucky_word_partial_solve_wit_1.
Axiom proof_of_lucky_word_partial_solve_wit_2 : lucky_word_partial_solve_wit_2.
Axiom proof_of_lucky_word_partial_solve_wit_3 : lucky_word_partial_solve_wit_3.
Axiom proof_of_lucky_word_partial_solve_wit_4 : lucky_word_partial_solve_wit_4.
Axiom proof_of_lucky_word_partial_solve_wit_5 : lucky_word_partial_solve_wit_5.
Axiom proof_of_lucky_word_partial_solve_wit_6_pure : lucky_word_partial_solve_wit_6_pure.
Axiom proof_of_lucky_word_partial_solve_wit_6 : lucky_word_partial_solve_wit_6.

End VC_Correct.
