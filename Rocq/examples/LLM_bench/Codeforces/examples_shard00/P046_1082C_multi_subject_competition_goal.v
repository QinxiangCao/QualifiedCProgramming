From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib.
Local Open Scope sac.

(*----- Function cmp_candidate -----*)

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH2 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH6 : (n = ((@Zlength (Z * Z)) (students)))) (PreH7 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  ((( &( "total" ) )) # Ptr  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a (2 * n ) raw )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (retval: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation students sorted )) (PreH2 : (CandidatesSorted sorted )) (PreH3 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH4 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i sorted inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i sorted inhabitant))))))) (PreH6 : (retval <> 0)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH8 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH12 : (n = ((@Zlength (Z * Z)) (students)))) (PreH13 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
  **  ((( &( "total" ) )) # Ptr  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  ((( &( "prefix" ) )) # Int64  |->_)
  **  ((( &( "j" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition solver_safety_wit_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition solver_safety_wit_6 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_7 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_8 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) )) ”
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) )) ”
).

Definition solver_safety_wit_8_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_8_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((INT64_MIN) <= (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) )) ”
.

Definition solver_safety_wit_9 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (((2 * j ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * j ) + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((2 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * j )) ”
.

Definition solver_safety_wit_11 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_12 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> prefix)
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "prefix" ) )) # Int64  |-> (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ))
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "prefix" ) )) # Int64  |-> (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ))
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_15 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "prefix" ) )) # Int64  |-> (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ))
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (((j + 1 ) - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((j + 1 ) - i )) ”
.

Definition solver_safety_wit_16 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Int64Array.full total (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "prefix" ) )) # Int64  |-> (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ))
|--
  “ (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) ”
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Int64Array.full total (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "prefix" ) )) # Int64  |-> (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ))
|--
  “ (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) ”
).

Definition solver_safety_wit_16_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Int64Array.full total (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "prefix" ) )) # Int64  |-> (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ))
|--
  “ (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_16_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Int64Array.full total (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "prefix" ) )) # Int64  |-> (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ))
|--
  “ ((INT64_MIN) <= ((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) ”
.

Definition solver_safety_wit_17 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (Int64Array.full total (n + 1 ) totals )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> (Znth k totals 0))
  **  (IntArray.full a (2 * n ) raw_sorted )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_20 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (Int64Array.full total (n + 1 ) totals )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full a (2 * n ) raw_sorted )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_entail_wit_1 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (retval: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation students sorted )) (PreH2 : (CandidatesSorted sorted )) (PreH3 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH4 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i sorted inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i sorted inhabitant))))))) (PreH6 : (retval <> 0)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH8 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH12 : (n = ((@Zlength (Z * Z)) (students)))) (PreH13 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
|--
  EX (sorted_2: (@list (Z * Z)))  (raw_sorted_2: (@list Z))  (totals: (@list Z)) ,
  “ (retval <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted_2 ) ”
  &&  “ (CandidatesSorted sorted_2 ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted_2)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted_2 0) = ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted_2 0) = ((@snd Z Z) ((Znth k sorted_2 inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted_2 inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted_2 inhabitant))) <= 10000)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (CompetitionOuterState sorted_2 0 totals ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (0 * 10000 )))) ”
  &&  (IntArray.full a (2 * n ) raw_sorted_2 )
  **  (Int64Array.full retval (n + 1 ) totals )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (retval: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation students sorted )) (PreH2 : (CandidatesSorted sorted )) (PreH3 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH4 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i sorted inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i sorted inhabitant))))))) (PreH6 : (retval <> 0)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH8 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH12 : (n = ((@Zlength (Z * Z)) (students)))) (PreH13 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k <= ((@Zlength (Z * Z)) (sorted)))) -> ((0 <= (Znth k ((@repeat_Z Z) (0) ((((@Zlength (Z * Z)) (sorted)) + 1 ))) 0)) /\ ((Znth k ((@repeat_Z Z) (0) ((((@Zlength (Z * Z)) (sorted)) + 1 ))) 0) <= (0 * 10000 )))) ”
  &&  “ (CompetitionOuterState sorted 0 ((@repeat_Z Z) (0) ((n + 1 ))) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (sorted)))) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (sorted)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (sorted)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (retval: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation students sorted )) (PreH2 : (CandidatesSorted sorted )) (PreH3 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH4 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i sorted inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i sorted inhabitant))))))) (PreH6 : (retval <> 0)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH8 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH12 : (n = ((@Zlength (Z * Z)) (students)))) (PreH13 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  forall (k : Z), (((0 <= k) /\ (k <= ((@Zlength (Z * Z)) (sorted)))) -> ((0 <= (Znth k ((@repeat_Z Z) (0) ((((@Zlength (Z * Z)) (sorted)) + 1 ))) 0)) /\ ((Znth k ((@repeat_Z Z) (0) ((((@Zlength (Z * Z)) (sorted)) + 1 ))) 0) <= (0 * 10000 ))))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (retval: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation students sorted )) (PreH2 : (CandidatesSorted sorted )) (PreH3 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH4 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i sorted inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i sorted inhabitant))))))) (PreH6 : (retval <> 0)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH8 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH12 : (n = ((@Zlength (Z * Z)) (students)))) (PreH13 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  (CompetitionOuterState sorted 0 ((@repeat_Z Z) (0) ((n + 1 ))) )
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (retval: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation students sorted )) (PreH2 : (CandidatesSorted sorted )) (PreH3 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH4 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i sorted inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i sorted inhabitant))))))) (PreH6 : (retval <> 0)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH8 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH12 : (n = ((@Zlength (Z * Z)) (students)))) (PreH13 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (sorted)))) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))
.

Definition solver_entail_wit_1_split_goal_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (retval: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation students sorted )) (PreH2 : (CandidatesSorted sorted )) (PreH3 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH4 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i sorted inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i sorted inhabitant))))))) (PreH6 : (retval <> 0)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH8 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH12 : (n = ((@Zlength (Z * Z)) (students)))) (PreH13 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (sorted)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))
.

Definition solver_entail_wit_1_split_goal_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (retval: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (Permutation students sorted )) (PreH2 : (CandidatesSorted sorted )) (PreH3 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH4 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i sorted inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i sorted inhabitant))))))) (PreH6 : (retval <> 0)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH8 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH12 : (n = ((@Zlength (Z * Z)) (students)))) (PreH13 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (sorted)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))
.

Definition solver_entail_wit_2 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  EX (sorted_2: (@list (Z * Z)))  (raw_sorted_2: (@list Z))  (totals_2: (@list Z)) ,
  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted_2 ) ”
  &&  “ (CandidatesSorted sorted_2 ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted_2)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted_2 0) = ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted_2 0) = ((@snd Z Z) ((Znth k sorted_2 inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted_2 inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted_2 inhabitant))) <= 10000)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((-10000) * (i - i ) ) <= 0) ”
  &&  “ (0 <= (10000 * (i - i ) )) ”
  &&  “ (CompetitionInnerState sorted_2 i i 0 totals_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals_2 0)) /\ ((Znth k totals_2 0) <= (i * 10000 )))) ”
  &&  “ forall (k : Z), ((((i - i ) < k) /\ (k <= n)) -> ((Znth k totals_2 0) <= (i * 10000 ))) ”
  &&  (IntArray.full a (2 * n ) raw_sorted_2 )
  **  (Int64Array.full total (n + 1 ) totals_2 )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  TT && emp 
|--
  “ forall (k : Z), ((((i - i ) < k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((Znth k totals 0) <= (i * 10000 ))) ”
  &&  “ (CompetitionInnerState students i i 0 totals ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant)))))) ”
  &&  “ (CandidatesSorted students ) ”
  &&  “ (Permutation students students ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  forall (k : Z), ((((i - i ) < k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((Znth k totals 0) <= (i * 10000 )))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  (CompetitionInnerState students i i 0 totals )
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))
.

Definition solver_entail_wit_2_split_goal_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant))))))
.

Definition solver_entail_wit_2_split_goal_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  (CandidatesSorted students )
.

Definition solver_entail_wit_2_split_goal_6 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  (Permutation students students )
.

Definition solver_entail_wit_3_1 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Int64Array.full total (n + 1 ) ((@replace_Znth Z) (((j + 1 ) - i )) (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) (totals)) )
  **  (IntArray.full a (2 * n ) raw_sorted )
|--
  EX (sorted_2: (@list (Z * Z)))  (raw_sorted_2: (@list Z))  (totals_2: (@list Z)) ,
  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted_2 ) ”
  &&  “ (CandidatesSorted sorted_2 ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted_2)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted_2 0) = ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted_2 0) = ((@snd Z Z) ((Znth k sorted_2 inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted_2 inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted_2 inhabitant))) <= 10000)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (((-10000) * ((j + 1 ) - i ) ) <= (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) )) ”
  &&  “ ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= (10000 * ((j + 1 ) - i ) )) ”
  &&  “ (CompetitionInnerState sorted_2 i (j + 1 ) (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) totals_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals_2 0)) /\ ((Znth k totals_2 0) <= ((j + 1 ) * 10000 )))) ”
  &&  “ forall (k : Z), (((((j + 1 ) - i ) < k) /\ (k <= n)) -> ((Znth k totals_2 0) <= (i * 10000 ))) ”
  &&  (IntArray.full a (2 * n ) raw_sorted_2 )
  **  (Int64Array.full total (n + 1 ) totals_2 )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  TT && emp 
|--
  “ forall (k : Z), (((((j + 1 ) - i ) < k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((Znth k ((@replace_Znth Z) (((j + 1 ) - i )) (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) (totals)) 0) <= (i * 10000 ))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((0 <= (Znth k ((@replace_Znth Z) (((j + 1 ) - i )) (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) (totals)) 0)) /\ ((Znth k ((@replace_Znth Z) (((j + 1 ) - i )) (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) (totals)) 0) <= ((j + 1 ) * 10000 )))) ”
  &&  “ (CompetitionInnerState students i (j + 1 ) (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) ((@replace_Znth Z) (((j + 1 ) - i )) (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) (totals)) ) ”
  &&  “ ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= (10000 * ((j + 1 ) - i ) )) ”
  &&  “ (((-10000) * ((j + 1 ) - i ) ) <= (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant)))))) ”
  &&  “ (CandidatesSorted students ) ”
  &&  “ (Permutation students students ) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((((j + 1 ) - i ) < k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((Znth k ((@replace_Znth Z) (((j + 1 ) - i )) (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) (totals)) 0) <= (i * 10000 )))
.

Definition solver_entail_wit_3_1_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((0 <= (Znth k ((@replace_Znth Z) (((j + 1 ) - i )) (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) (totals)) 0)) /\ ((Znth k ((@replace_Znth Z) (((j + 1 ) - i )) (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) (totals)) 0) <= ((j + 1 ) * 10000 ))))
.

Definition solver_entail_wit_3_1_split_goal_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (CompetitionInnerState students i (j + 1 ) (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) ((@replace_Znth Z) (((j + 1 ) - i )) (((Znth ((j + 1 ) - i ) totals 0) + (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) )) (totals)) )
.

Definition solver_entail_wit_3_1_split_goal_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= (10000 * ((j + 1 ) - i ) ))
.

Definition solver_entail_wit_3_1_split_goal_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (((-10000) * ((j + 1 ) - i ) ) <= (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ))
.

Definition solver_entail_wit_3_1_split_goal_6 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))
.

Definition solver_entail_wit_3_1_split_goal_7 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant))))))
.

Definition solver_entail_wit_3_1_split_goal_8 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (CandidatesSorted students )
.

Definition solver_entail_wit_3_1_split_goal_9 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Permutation students students )
.

Definition solver_entail_wit_3_2 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  EX (sorted_2: (@list (Z * Z)))  (raw_sorted_2: (@list Z))  (totals_2: (@list Z)) ,
  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted_2 ) ”
  &&  “ (CandidatesSorted sorted_2 ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted_2)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted_2 0) = ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted_2 0) = ((@snd Z Z) ((Znth k sorted_2 inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted_2 inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted_2 inhabitant))) <= 10000)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (((-10000) * ((j + 1 ) - i ) ) <= (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) )) ”
  &&  “ ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= (10000 * ((j + 1 ) - i ) )) ”
  &&  “ (CompetitionInnerState sorted_2 i (j + 1 ) (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) totals_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals_2 0)) /\ ((Znth k totals_2 0) <= ((j + 1 ) * 10000 )))) ”
  &&  “ forall (k : Z), (((((j + 1 ) - i ) < k) /\ (k <= n)) -> ((Znth k totals_2 0) <= (i * 10000 ))) ”
  &&  (IntArray.full a (2 * n ) raw_sorted_2 )
  **  (Int64Array.full total (n + 1 ) totals_2 )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  TT && emp 
|--
  “ forall (k : Z), (((((j + 1 ) - i ) < k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((Znth k totals 0) <= (i * 10000 ))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= ((j + 1 ) * 10000 )))) ”
  &&  “ (CompetitionInnerState students i (j + 1 ) (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) totals ) ”
  &&  “ (((-10000) * ((j + 1 ) - i ) ) <= (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant)))))) ”
  &&  “ (CandidatesSorted students ) ”
  &&  “ (Permutation students students ) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((((j + 1 ) - i ) < k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((Znth k totals 0) <= (i * 10000 )))
.

Definition solver_entail_wit_3_2_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k <= ((@Zlength (Z * Z)) (students)))) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= ((j + 1 ) * 10000 ))))
.

Definition solver_entail_wit_3_2_split_goal_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (CompetitionInnerState students i (j + 1 ) (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) totals )
.

Definition solver_entail_wit_3_2_split_goal_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (((-10000) * ((j + 1 ) - i ) ) <= (prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ))
.

Definition solver_entail_wit_3_2_split_goal_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))
.

Definition solver_entail_wit_3_2_split_goal_6 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant))))))
.

Definition solver_entail_wit_3_2_split_goal_7 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (CandidatesSorted students )
.

Definition solver_entail_wit_3_2_split_goal_8 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) <= 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Permutation students students )
.

Definition solver_entail_wit_4_1 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  EX (sorted_2: (@list (Z * Z)))  (raw_sorted_2: (@list Z))  (totals_2: (@list Z)) ,
  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted_2 ) ”
  &&  “ (CandidatesSorted sorted_2 ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted_2)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted_2 0) = ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted_2 0) = ((@snd Z Z) ((Znth k sorted_2 inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted_2 inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted_2 inhabitant))) <= 10000)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (CompetitionOuterState sorted_2 j totals_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals_2 0)) /\ ((Znth k totals_2 0) <= (j * 10000 )))) ”
  &&  (IntArray.full a (2 * n ) raw_sorted_2 )
  **  (Int64Array.full total (n + 1 ) totals_2 )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  TT && emp 
|--
  “ (CompetitionOuterState students j totals ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant)))))) ”
  &&  “ (CandidatesSorted students ) ”
  &&  “ (Permutation students students ) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (CompetitionOuterState students j totals )
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))
.

Definition solver_entail_wit_4_1_split_goal_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant))))))
.

Definition solver_entail_wit_4_1_split_goal_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (CandidatesSorted students )
.

Definition solver_entail_wit_4_1_split_goal_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Permutation students students )
.

Definition solver_entail_wit_4_2 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) <> (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  EX (sorted_2: (@list (Z * Z)))  (raw_sorted_2: (@list Z))  (totals_2: (@list Z)) ,
  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted_2 ) ”
  &&  “ (CandidatesSorted sorted_2 ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted_2)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted_2 0) = ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted_2 0) = ((@snd Z Z) ((Znth k sorted_2 inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted_2 inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted_2 inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted_2 inhabitant))) <= 10000)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (CompetitionOuterState sorted_2 j totals_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals_2 0)) /\ ((Znth k totals_2 0) <= (j * 10000 )))) ”
  &&  (IntArray.full a (2 * n ) raw_sorted_2 )
  **  (Int64Array.full total (n + 1 ) totals_2 )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) <> (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  TT && emp 
|--
  “ (CompetitionOuterState students j totals ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant)))))) ”
  &&  “ (CandidatesSorted students ) ”
  &&  “ (Permutation students students ) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) <> (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (CompetitionOuterState students j totals )
.

Definition solver_entail_wit_4_2_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) <> (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))
.

Definition solver_entail_wit_4_2_split_goal_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) <> (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  forall (k : Z), (((0 <= k) /\ (k < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k students inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k students inhabitant))))))
.

Definition solver_entail_wit_4_2_split_goal_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) <> (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (CandidatesSorted students )
.

Definition solver_entail_wit_4_2_split_goal_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) <> (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Permutation students students )
.

Definition solver_entail_wit_5 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  EX (sorted_2: (@list (Z * Z)))  (raw_sorted_2: (@list Z))  (totals_2: (@list Z)) ,
  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted_2 ) ”
  &&  “ (CandidatesSorted sorted_2 ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted_2)) = (2 * n )) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted_2 0) = ((@fst Z Z) ((Znth p sorted_2 inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted_2 0) = ((@snd Z Z) ((Znth p sorted_2 inhabitant)))))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted_2 inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted_2 inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted_2 inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted_2 inhabitant))) <= 10000)))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (n + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n * 10000 )) ”
  &&  “ (CompetitionOuterState sorted_2 n totals_2 ) ”
  &&  “ (CompetitionAnswerPrefix totals_2 n (1 - 1 ) 0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals_2 0)) /\ ((Znth p totals_2 0) <= (n * 10000 )))) ”
  &&  (IntArray.full a (2 * n ) raw_sorted_2 )
  **  (Int64Array.full total (n + 1 ) totals_2 )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p <= ((@Zlength (Z * Z)) (students)))) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (((@Zlength (Z * Z)) (students)) * 10000 )))) ”
  &&  “ (CompetitionAnswerPrefix totals n (1 - 1 ) 0 ) ”
  &&  “ (CompetitionOuterState students n totals ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p students inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p students inhabitant)))))) ”
  &&  “ (CandidatesSorted students ) ”
  &&  “ (Permutation students students ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  forall (p : Z), (((0 <= p) /\ (p <= ((@Zlength (Z * Z)) (students)))) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (((@Zlength (Z * Z)) (students)) * 10000 ))))
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  (CompetitionAnswerPrefix totals n (1 - 1 ) 0 )
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  (CompetitionOuterState students n totals )
.

Definition solver_entail_wit_5_split_goal_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))
.

Definition solver_entail_wit_5_split_goal_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p students inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p students inhabitant))))))
.

Definition solver_entail_wit_5_split_goal_6 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  (CandidatesSorted students )
.

Definition solver_entail_wit_5_split_goal_7 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (CompetitionOuterState sorted i totals )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (i * 10000 ))))),
  (Permutation students students )
.

Definition solver_entail_wit_6_1 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (Int64Array.full total (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
|--
  EX (sorted_2: (@list (Z * Z)))  (raw_sorted_2: (@list Z))  (totals_2: (@list Z)) ,
  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted_2 ) ”
  &&  “ (CandidatesSorted sorted_2 ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted_2)) = (2 * n )) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted_2 0) = ((@fst Z Z) ((Znth p sorted_2 inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted_2 0) = ((@snd Z Z) ((Znth p sorted_2 inhabitant)))))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted_2 inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted_2 inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted_2 inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted_2 inhabitant))) <= 10000)))) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= (Znth k totals 0)) ”
  &&  “ ((Znth k totals 0) <= (n * 10000 )) ”
  &&  “ (CompetitionOuterState sorted_2 n totals_2 ) ”
  &&  “ (CompetitionAnswerPrefix totals_2 n ((k + 1 ) - 1 ) (Znth k totals 0) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals_2 0)) /\ ((Znth p totals_2 0) <= (n * 10000 )))) ”
  &&  (IntArray.full a (2 * n ) raw_sorted_2 )
  **  (Int64Array.full total (n + 1 ) totals_2 )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  TT && emp 
|--
  “ (CompetitionAnswerPrefix totals n ((k + 1 ) - 1 ) (Znth k totals 0) ) ”
  &&  “ (CompetitionOuterState students n totals ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p students inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p students inhabitant)))))) ”
  &&  “ (CandidatesSorted students ) ”
  &&  “ (Permutation students students ) ”
  &&  emp
).

Definition solver_entail_wit_6_1_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (CompetitionAnswerPrefix totals n ((k + 1 ) - 1 ) (Znth k totals 0) )
.

Definition solver_entail_wit_6_1_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (CompetitionOuterState students n totals )
.

Definition solver_entail_wit_6_1_split_goal_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))
.

Definition solver_entail_wit_6_1_split_goal_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p students inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p students inhabitant))))))
.

Definition solver_entail_wit_6_1_split_goal_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (CandidatesSorted students )
.

Definition solver_entail_wit_6_1_split_goal_6 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (Permutation students students )
.

Definition solver_entail_wit_6_2 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (Int64Array.full total (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
|--
  EX (sorted_2: (@list (Z * Z)))  (raw_sorted_2: (@list Z))  (totals_2: (@list Z)) ,
  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted_2 ) ”
  &&  “ (CandidatesSorted sorted_2 ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted_2)) = (2 * n )) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted_2 0) = ((@fst Z Z) ((Znth p sorted_2 inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted_2 0) = ((@snd Z Z) ((Znth p sorted_2 inhabitant)))))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted_2 inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted_2 inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted_2 inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted_2 inhabitant))) <= 10000)))) ”
  &&  “ (1 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (n + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (n * 10000 )) ”
  &&  “ (CompetitionOuterState sorted_2 n totals_2 ) ”
  &&  “ (CompetitionAnswerPrefix totals_2 n ((k + 1 ) - 1 ) answer ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals_2 0)) /\ ((Znth p totals_2 0) <= (n * 10000 )))) ”
  &&  (IntArray.full a (2 * n ) raw_sorted_2 )
  **  (Int64Array.full total (n + 1 ) totals_2 )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  TT && emp 
|--
  “ (CompetitionAnswerPrefix totals n ((k + 1 ) - 1 ) answer ) ”
  &&  “ (CompetitionOuterState students n totals ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000)))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p students inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p students inhabitant)))))) ”
  &&  “ (CandidatesSorted students ) ”
  &&  “ (Permutation students students ) ”
  &&  emp
).

Definition solver_entail_wit_6_2_split_goal_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (CompetitionAnswerPrefix totals n ((k + 1 ) - 1 ) answer )
.

Definition solver_entail_wit_6_2_split_goal_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (CompetitionOuterState students n totals )
.

Definition solver_entail_wit_6_2_split_goal_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))
.

Definition solver_entail_wit_6_2_split_goal_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  forall (p : Z), (((0 <= p) /\ (p < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p students inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p students inhabitant))))))
.

Definition solver_entail_wit_6_2_split_goal_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (CandidatesSorted students )
.

Definition solver_entail_wit_6_2_split_goal_6 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) <= answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (Permutation students students )
.

Definition solver_return_wit_1 :=
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (k > n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (n * 10000 ))) (PreH20 : (CompetitionOuterState sorted n totals )) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (IntArray.full a (2 * n ) raw_sorted )
|--
  EX (students_after: (@list (Z * Z)))  (raw_after: (@list Z)) ,
  “ (Spec m students answer ) ”
  &&  “ (Permutation students students_after ) ”
  &&  “ (((@Zlength Z) (raw_after)) = (2 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw_after 0) = ((@fst Z Z) ((Znth i students_after inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_after 0) = ((@snd Z Z) ((Znth i students_after inhabitant)))))) ”
  &&  (IntArray.full a (2 * n ) raw_after )
) \/
(
forall (students: (@list (Z * Z))) (raw: (@list Z)) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (k > n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (n * 10000 ))) (PreH20 : (CompetitionOuterState sorted n totals )) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  TT && emp 
|--
  EX (students_after: (@list (Z * Z))) ,
  “ (Spec m students answer ) ”
  &&  “ (Permutation students students_after ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((Znth (2 * i ) raw_sorted 0) = ((@fst Z Z) ((Znth i students_after inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth i students_after inhabitant)))))) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH2 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH6 : (n = ((@Zlength (Z * Z)) (students)))) (PreH7 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  (IntArray.full a (2 * n ) raw )
|--
  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) = (n + 1 )) ”
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength (Z * Z)) (students)) <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000)))) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant)))))) ”
  &&  (IntArray.full a (2 * n ) raw )
.

Definition solver_partial_solve_wit_2 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength (Z * Z)) (students)))) (PreH3 : (((@Zlength (Z * Z)) (students)) <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000))))) (PreH7 : (n = ((@Zlength (Z * Z)) (students)))) (PreH8 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant))))))),
  (Int64Array.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
  **  (IntArray.full a (2 * n ) raw )
|--
  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant)))))) ”
  &&  “ (retval <> 0) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength (Z * Z)) (students)) <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (students)))) -> (((1 <= ((@fst Z Z) ((Znth i students inhabitant)))) /\ (((@fst Z Z) ((Znth i students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth i students inhabitant)))) /\ (((@snd Z Z) ((Znth i students inhabitant))) <= 10000)))) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth (2 * i ) raw 0) = ((@fst Z Z) ((Znth i students inhabitant)))) /\ ((Znth ((2 * i ) + 1 ) raw 0) = ((@snd Z Z) ((Znth i students inhabitant)))))) ”
  &&  (IntArray.full a (2 * n ) raw )
  **  (Int64Array.full retval (n + 1 ) ((@repeat_Z Z) (0) ((n + 1 ))) )
.

Definition solver_partial_solve_wit_3 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (j < n) ”
  &&  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted ) ”
  &&  “ (CandidatesSorted sorted ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((-10000) * (j - i ) ) <= prefix) ”
  &&  “ (prefix <= (10000 * (j - i ) )) ”
  &&  “ (CompetitionInnerState sorted i j prefix totals ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 )))) ”
  &&  “ forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 ))) ”
  &&  (((a + ((2 * j ) * sizeof(INT)))) # Int  |-> (Znth (2 * j ) raw_sorted 0))
  **  (IntArray.missing_i a (2 * j ) 0 (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
.

Definition solver_partial_solve_wit_4 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : (j < n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (i <= j)) (PreH19 : (j <= n)) (PreH20 : (((-10000) * (j - i ) ) <= prefix)) (PreH21 : (prefix <= (10000 * (j - i ) ))) (PreH22 : (CompetitionInnerState sorted i j prefix totals )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH24 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (j < n) ”
  &&  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted ) ”
  &&  “ (CandidatesSorted sorted ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((-10000) * (j - i ) ) <= prefix) ”
  &&  “ (prefix <= (10000 * (j - i ) )) ”
  &&  “ (CompetitionInnerState sorted i j prefix totals ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 )))) ”
  &&  “ forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 ))) ”
  &&  (((a + ((2 * i ) * sizeof(INT)))) # Int  |-> (Znth (2 * i ) raw_sorted 0))
  **  (IntArray.missing_i a (2 * i ) 0 (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
.

Definition solver_partial_solve_wit_5 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH2 : (j < n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (i <= j)) (PreH20 : (j <= n)) (PreH21 : (((-10000) * (j - i ) ) <= prefix)) (PreH22 : (prefix <= (10000 * (j - i ) ))) (PreH23 : (CompetitionInnerState sorted i j prefix totals )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH25 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0)) ”
  &&  “ (j < n) ”
  &&  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted ) ”
  &&  “ (CandidatesSorted sorted ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((-10000) * (j - i ) ) <= prefix) ”
  &&  “ (prefix <= (10000 * (j - i ) )) ”
  &&  “ (CompetitionInnerState sorted i j prefix totals ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 )))) ”
  &&  “ forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 ))) ”
  &&  (((a + (((2 * j ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * j ) + 1 ) raw_sorted 0))
  **  (IntArray.missing_i a ((2 * j ) + 1 ) 0 (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
.

Definition solver_partial_solve_wit_6 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0) ”
  &&  “ ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0)) ”
  &&  “ (j < n) ”
  &&  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted ) ”
  &&  “ (CandidatesSorted sorted ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((-10000) * (j - i ) ) <= prefix) ”
  &&  “ (prefix <= (10000 * (j - i ) )) ”
  &&  “ (CompetitionInnerState sorted i j prefix totals ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 )))) ”
  &&  “ forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 ))) ”
  &&  (((total + (((j + 1 ) - i ) * sizeof(INT64)))) # Int64  |-> (Znth ((j + 1 ) - i ) totals 0))
  **  (Int64Array.missing_i total ((j + 1 ) - i ) 0 (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
.

Definition solver_partial_solve_wit_7 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (i: Z) (j: Z) (prefix: Z)  `(Inhabited (Z * Z)) (PreH1 : ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0)) (PreH2 : ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0))) (PreH3 : (j < n)) (PreH4 : (total <> 0)) (PreH5 : (n = ((@Zlength (Z * Z)) (students)))) (PreH6 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000))))) (PreH12 : (Permutation students sorted )) (PreH13 : (CandidatesSorted sorted )) (PreH14 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH15 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant))))))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000))))) (PreH18 : (0 <= i)) (PreH19 : (i < n)) (PreH20 : (i <= j)) (PreH21 : (j <= n)) (PreH22 : (((-10000) * (j - i ) ) <= prefix)) (PreH23 : (prefix <= (10000 * (j - i ) ))) (PreH24 : (CompetitionInnerState sorted i j prefix totals )) (PreH25 : forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 ))))) (PreH26 : forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 )))),
  (Int64Array.full total (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
|--
  “ ((prefix + (Znth ((2 * j ) + 1 ) raw_sorted 0) ) > 0) ”
  &&  “ ((Znth (2 * j ) raw_sorted 0) = (Znth (2 * i ) raw_sorted 0)) ”
  &&  “ (j < n) ”
  &&  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k students inhabitant)))) /\ (((@fst Z Z) ((Znth k students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k students inhabitant)))) /\ (((@snd Z Z) ((Znth k students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted ) ”
  &&  “ (CandidatesSorted sorted ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted)) = (2 * n )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((Znth (2 * k ) raw_sorted 0) = ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ ((Znth ((2 * k ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth k sorted inhabitant)))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((1 <= ((@fst Z Z) ((Znth k sorted inhabitant)))) /\ (((@fst Z Z) ((Znth k sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth k sorted inhabitant)))) /\ (((@snd Z Z) ((Znth k sorted inhabitant))) <= 10000)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (i <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((-10000) * (j - i ) ) <= prefix) ”
  &&  “ (prefix <= (10000 * (j - i ) )) ”
  &&  “ (CompetitionInnerState sorted i j prefix totals ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k <= n)) -> ((0 <= (Znth k totals 0)) /\ ((Znth k totals 0) <= (j * 10000 )))) ”
  &&  “ forall (k : Z), ((((j - i ) < k) /\ (k <= n)) -> ((Znth k totals 0) <= (i * 10000 ))) ”
  &&  (((total + (((j + 1 ) - i ) * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i total ((j + 1 ) - i ) 0 (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
.

Definition solver_partial_solve_wit_8 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (k <= n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (n * 10000 ))) (PreH20 : (CompetitionOuterState sorted n totals )) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (k <= n) ”
  &&  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted ) ”
  &&  “ (CandidatesSorted sorted ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted)) = (2 * n )) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant)))))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000)))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= (n + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (n * 10000 )) ”
  &&  “ (CompetitionOuterState sorted n totals ) ”
  &&  “ (CompetitionAnswerPrefix totals n (k - 1 ) answer ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 )))) ”
  &&  (((total + (k * sizeof(INT64)))) # Int64  |-> (Znth k totals 0))
  **  (Int64Array.missing_i total k 0 (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
.

Definition solver_partial_solve_wit_9 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : ((Znth k totals 0) > answer)) (PreH2 : (k <= n)) (PreH3 : (total <> 0)) (PreH4 : (n = ((@Zlength (Z * Z)) (students)))) (PreH5 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 100000)) (PreH10 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH11 : (Permutation students sorted )) (PreH12 : (CandidatesSorted sorted )) (PreH13 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH14 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH17 : (1 <= k)) (PreH18 : (k <= (n + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (n * 10000 ))) (PreH21 : (CompetitionOuterState sorted n totals )) (PreH22 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (Int64Array.full total (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
|--
  “ ((Znth k totals 0) > answer) ”
  &&  “ (k <= n) ”
  &&  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted ) ”
  &&  “ (CandidatesSorted sorted ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted)) = (2 * n )) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant)))))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000)))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= (n + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (n * 10000 )) ”
  &&  “ (CompetitionOuterState sorted n totals ) ”
  &&  “ (CompetitionAnswerPrefix totals n (k - 1 ) answer ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 )))) ”
  &&  (((total + (k * sizeof(INT64)))) # Int64  |-> (Znth k totals 0))
  **  (Int64Array.missing_i total k 0 (n + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
.

Definition solver_partial_solve_wit_10 :=
forall (students: (@list (Z * Z))) (raw: (@list Z)) (a: Z) (n: Z) (m: Z) (sorted: (@list (Z * Z))) (raw_sorted: (@list Z)) (totals: (@list Z)) (total: Z) (k: Z) (answer: Z)  `(Inhabited (Z * Z)) (PreH1 : (k > n)) (PreH2 : (total <> 0)) (PreH3 : (n = ((@Zlength (Z * Z)) (students)))) (PreH4 : (((@Zlength Z) (raw)) = (2 * n ))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 100000)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000))))) (PreH10 : (Permutation students sorted )) (PreH11 : (CandidatesSorted sorted )) (PreH12 : (((@Zlength (Z * Z)) (sorted)) = n)) (PreH13 : (((@Zlength Z) (raw_sorted)) = (2 * n ))) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant))))))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000))))) (PreH16 : (1 <= k)) (PreH17 : (k <= (n + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (n * 10000 ))) (PreH20 : (CompetitionOuterState sorted n totals )) (PreH21 : (CompetitionAnswerPrefix totals n (k - 1 ) answer )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 ))))),
  (IntArray.full a (2 * n ) raw_sorted )
  **  (Int64Array.full total (n + 1 ) totals )
|--
  “ (k > n) ”
  &&  “ (total <> 0) ”
  &&  “ (n = ((@Zlength (Z * Z)) (students))) ”
  &&  “ (((@Zlength Z) (raw)) = (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p students inhabitant)))) /\ (((@fst Z Z) ((Znth p students inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p students inhabitant)))) /\ (((@snd Z Z) ((Znth p students inhabitant))) <= 10000)))) ”
  &&  “ (Permutation students sorted ) ”
  &&  “ (CandidatesSorted sorted ) ”
  &&  “ (((@Zlength (Z * Z)) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (raw_sorted)) = (2 * n )) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((Znth (2 * p ) raw_sorted 0) = ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ ((Znth ((2 * p ) + 1 ) raw_sorted 0) = ((@snd Z Z) ((Znth p sorted inhabitant)))))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((1 <= ((@fst Z Z) ((Znth p sorted inhabitant)))) /\ (((@fst Z Z) ((Znth p sorted inhabitant))) <= m)) /\ (((-10000) <= ((@snd Z Z) ((Znth p sorted inhabitant)))) /\ (((@snd Z Z) ((Znth p sorted inhabitant))) <= 10000)))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= (n + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (n * 10000 )) ”
  &&  “ (CompetitionOuterState sorted n totals ) ”
  &&  “ (CompetitionAnswerPrefix totals n (k - 1 ) answer ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p <= n)) -> ((0 <= (Znth p totals 0)) /\ ((Znth p totals 0) <= (n * 10000 )))) ”
  &&  (Int64Array.full total (((@Zlength (Z * Z)) (students)) + 1 ) totals )
  **  (IntArray.full a (2 * n ) raw_sorted )
.

Module Type VC_Correct.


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
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.

End VC_Correct.
