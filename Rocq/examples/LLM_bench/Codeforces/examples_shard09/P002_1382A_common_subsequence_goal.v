From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P002_1382A_common_subsequence_c_program.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P002_1382A_common_subsequence_c_program_spec.
Import P002_1382A_common_subsequence_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_lib.
Local Open Scope sac_scope.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (m = ((@Zlength Z) (right)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH9 : (0 <= (1001 * sizeof(CHAR)))) (PreH10 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (m = ((@Zlength Z) (right)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH9 : (0 <= (1001 * sizeof(CHAR)))) (PreH10 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (( &( "seen" ) ) + (0 * sizeof(CHAR))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= (1001 * sizeof(CHAR)))) (PreH11 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) ((@repeat_Z Z) (0) ((1001 * sizeof(CHAR)))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (CharArray.full ( &( "seen" ) ) 1001 ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) )
  **  (IntArray.full a n left )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m right )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (CharArray.full ( &( "seen" ) ) 1001 ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) )
  **  (IntArray.full a n left )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m right )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (IntArray.full a n left )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) = 0)),
  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full b m right )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n left )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) = 0)),
  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full b m right )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n left )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i left 0)) /\ ((Znth i left 0) <= 1000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i right 0)) /\ ((Znth i right 0) <= 1000)))) (PreH7 : (n = ((@Zlength Z) (left)))) (PreH8 : (m = ((@Zlength Z) (right)))),
  (CharArray.undef_full ( &( "seen" ) ) 1001 )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= (1001 * sizeof(CHAR))) ”
  &&  “ ((1001 * sizeof(CHAR)) < INT_MAX) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i left 0)) /\ ((Znth i left 0) <= 1000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i right 0)) /\ ((Znth i right 0) <= 1000)))) (PreH7 : (n = ((@Zlength Z) (left)))) (PreH8 : (m = ((@Zlength Z) (right)))),
  (CharArray.undef_full ( &( "seen" ) ) 1001 )
|--
  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
).

Definition solver_entail_wit_1_split_goal_spatial :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i left 0)) /\ ((Znth i left 0) <= 1000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i right 0)) /\ ((Znth i right 0) <= 1000)))) (PreH7 : (n = ((@Zlength Z) (left)))) (PreH8 : (m = ((@Zlength Z) (right)))),
  (CharArray.undef_full ( &( "seen" ) ) 1001 )
|--
  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
.

Definition solver_entail_wit_2 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (( &( "seen" ) ) + (0 * sizeof(CHAR))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= (1001 * sizeof(CHAR)))) (PreH11 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  (CharArray.full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) ((@repeat_Z Z) (0) ((1001 * sizeof(CHAR)))) )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  EX (seen_l: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < 0)) /\ ((Znth k left 0) = v))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (( &( "seen" ) ) + (0 * sizeof(CHAR))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= (1001 * sizeof(CHAR)))) (PreH11 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  (CharArray.full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) ((@repeat_Z Z) (0) ((1001 * sizeof(CHAR)))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < 0)) /\ ((Znth k left 0) = v))) ”
  &&  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
).

Definition solver_entail_wit_3 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (CharArray.full ( &( "seen" ) ) 1001 ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  EX (seen_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l_2 0) = 0) \/ ((Znth v seen_l_2 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (Znth k left 0) seen_l_2 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l_2 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ ((Znth k left 0) = v))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l_2 )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  TT && emp 
|--
  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (Znth k left 0) ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1)) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 0) \/ ((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)))) = 1001) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ ((Znth k left 0) = v)))
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (Znth k left 0) ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1))
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 0) \/ ((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1)))
.

Definition solver_entail_wit_3_split_goal_4 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (((@Zlength Z) (((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)))) = 1001)
.

Definition solver_entail_wit_4 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  EX (seen_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l_2 0) = 0) \/ ((Znth v seen_l_2 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l_2 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l_2 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k right 0) seen_l_2 0) = 0)) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l_2 )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k right 0) seen_l 0) = 0)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k right 0) seen_l 0) = 0))
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))
.

Definition solver_entail_wit_4_split_goal_3 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))
.

Definition solver_entail_wit_5 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) = 0)),
  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full b m right )
  **  (IntArray.full a n left )
|--
  EX (seen_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l_2 0) = 0) \/ ((Znth v seen_l_2 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l_2 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l_2 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (j + 1 ))) -> ((Znth (Znth k right 0) seen_l_2 0) = 0)) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l_2 )
.

Definition solver_return_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  (EX (out: (@option (@list Z))) ,
  “ (Spec left right out ) ”
  &&  “ (out = (@None (@list Z))) ”
  &&  “ (0 = 0) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))
  ||
  (EX (out_2: (@option (@list Z))) ,
  “ (Spec left right out_2 ) ”
  &&  “ (out_2 = ((@Some (@list Z)) (((@cons Z) (0) ((@nil Z)))))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))
.

Definition solver_return_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) <> 0)),
  (IntArray.full b m right )
  **  (IntArray.full a n left )
|--
  (EX (out: (@option (@list Z))) ,
  “ (Spec left right out ) ”
  &&  “ (out = (@None (@list Z))) ”
  &&  “ ((Znth j right 0) = 0) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))
  ||
  (EX (out_2: (@option (@list Z))) ,
  “ (Spec left right out_2 ) ”
  &&  “ (out_2 = ((@Some (@list Z)) (((@cons Z) ((Znth j right 0)) ((@nil Z)))))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))
.

Definition solver_partial_solve_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (m = ((@Zlength Z) (right)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH9 : (0 <= (1001 * sizeof(CHAR)))) (PreH10 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
|--
  “ (0 <= (1001 * sizeof(CHAR))) ”
  &&  “ ((1001 * sizeof(CHAR)) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 127) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= (1001 * sizeof(CHAR))) ”
  &&  “ ((1001 * sizeof(CHAR)) < INT_MAX) ”
  &&  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
.

Definition solver_partial_solve_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i left 0))
  **  (IntArray.missing_i a i 0 n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
.

Definition solver_partial_solve_wit_3 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v))) ”
  &&  (((( &( "seen" ) ) + ((Znth i left 0) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i ( &( "seen" ) ) (Znth i left 0) 0 1001 seen_l )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
.

Definition solver_partial_solve_wit_4 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (j < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0)) ”
  &&  (((b + (j * sizeof(INT)))) # Int  |-> (Znth j right 0))
  **  (IntArray.missing_i b j 0 m right )
  **  (IntArray.full a n left )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
.

Definition solver_partial_solve_wit_5 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))),
  (IntArray.full b m right )
  **  (IntArray.full a n left )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (j < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0)) ”
  &&  (((( &( "seen" ) ) + ((Znth j right 0) * sizeof(CHAR)))) # Char  |-> (Znth (Znth j right 0) seen_l 0))
  **  (CharArray.missing_i ( &( "seen" ) ) (Znth j right 0) 0 1001 seen_l )
  **  (IntArray.full b m right )
  **  (IntArray.full a n left )
.

Definition solver_partial_solve_wit_6 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) <> 0)),
  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full b m right )
  **  (IntArray.full a n left )
|--
  “ (j < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0)) ”
  &&  “ ((Znth (Znth j right 0) seen_l 0) <> 0) ”
  &&  (((b + (j * sizeof(INT)))) # Int  |-> (Znth j right 0))
  **  (IntArray.missing_i b j 0 m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full a n left )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.

End VC_Correct.
