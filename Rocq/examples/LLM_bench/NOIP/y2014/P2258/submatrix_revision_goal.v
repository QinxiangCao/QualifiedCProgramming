From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2258 Require Import submatrix_revision_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2258 Require Import submatrix_revision_c_program_spec.
Import submatrix_revision_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2258.submatrix_revision_lib.
Local Open Scope sac_scope.

(*----- Function abs -----*)

Definition abs_safety_wit_1 :=
forall (x: Z)  (PreH1 : (INT_MIN < x)) (PreH2 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (x <> (INT_MIN)) ”
.

Definition abs_return_wit_1 :=
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ (x = (Zabs (x))) ”
  &&  emp
).

Definition abs_return_wit_1_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  (x = (Zabs (x)))
.

Definition abs_return_wit_2 :=
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
) \/
(
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  TT && emp 
|--
  “ ((-x) = (Zabs (x))) ”
  &&  emp
).

Definition abs_return_wit_2_split_goal_1 :=
forall (x: Z)  (PreH1 : (x < 0)) (PreH2 : (INT_MIN < x)) (PreH3 : (x <= INT_MAX)),
  ((-x) = (Zabs (x)))
.

(*----- Function submatrix_columns -----*)

Definition submatrix_columns_safety_wit_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (vv0: (@list Z)) (hh0: (@list (@list Z))) (dd0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (((@Zlength (@list Z)) (g)) = n)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (hh0)) = m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16))),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv0 )
  **  (IntArray2.full horizontal m 16 hh0 )
  **  (IntArray.full dp 272 dd0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_columns_safety_wit_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : (((@Zlength (@list Z)) (g)) = n)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH18 : (((@Zlength (@list Z)) (hh)) = m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_columns_safety_wit_3 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : (((@Zlength (@list Z)) (g)) = n)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH18 : (((@Zlength (@list Z)) (hh)) = m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_4 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k <= r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  ((( &( "first_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((((Znth k rs0 0) * m ) + x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth k rs0 0) * m ) + x )) ”
.

Definition submatrix_columns_safety_wit_5 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k <= r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  ((( &( "first_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((Znth k rs0 0) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k rs0 0) * m )) ”
.

Definition submatrix_columns_safety_wit_6 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((((Znth (k - 1 ) rs0 0) * m ) + x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth (k - 1 ) rs0 0) * m ) + x )) ”
.

Definition submatrix_columns_safety_wit_7 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((Znth (k - 1 ) rs0 0) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (k - 1 ) rs0 0) * m )) ”
.

Definition submatrix_columns_safety_wit_8 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "second_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition submatrix_columns_safety_wit_9 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "second_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_10 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |->_)
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) )) ”
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |->_)
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) )) ”
).

Definition submatrix_columns_safety_wit_10_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |->_)
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition submatrix_columns_safety_wit_10_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |->_)
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((INT_MIN) <= (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) )) ”
.

Definition submatrix_columns_safety_wit_11 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((sum_2 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum_2 + retval )) ”
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((sum_2 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum_2 + retval )) ”
).

Definition submatrix_columns_safety_wit_11_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((sum_2 + retval ) <= INT_MAX) ”
.

Definition submatrix_columns_safety_wit_11_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((INT_MIN) <= (sum_2 + retval )) ”
.

Definition submatrix_columns_safety_wit_12 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + retval ))
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition submatrix_columns_safety_wit_13 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + retval ))
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_14 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k <= r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m ((@replace_Znth Z) (x) (sum_2) (vv)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition submatrix_columns_safety_wit_15 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k <= r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m ((@replace_Znth Z) (x) (sum_2) (vv)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_16 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : (((@Zlength (@list Z)) (g)) = n)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH18 : (((@Zlength (@list Z)) (hh)) = m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_columns_safety_wit_17 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (((@Zlength (@list Z)) (g)) = n)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH19 : (((@Zlength (@list Z)) (hh)) = m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition submatrix_columns_safety_wit_18 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (((@Zlength (@list Z)) (g)) = n)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH19 : (((@Zlength (@list Z)) (hh)) = m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_19 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (y < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : ((x + 1 ) <= y)) (PreH16 : (y <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_columns_safety_wit_20 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (y < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : ((x + 1 ) <= y)) (PreH16 : (y <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_columns_safety_wit_21 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k <= r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  ((( &( "first_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((((Znth k rs0 0) * m ) + x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth k rs0 0) * m ) + x )) ”
.

Definition submatrix_columns_safety_wit_22 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k <= r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  ((( &( "first_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((Znth k rs0 0) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k rs0 0) * m )) ”
.

Definition submatrix_columns_safety_wit_23 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((((Znth k rs0 0) * m ) + y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth k rs0 0) * m ) + y )) ”
.

Definition submatrix_columns_safety_wit_24 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((Znth k rs0 0) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth k rs0 0) * m )) ”
.

Definition submatrix_columns_safety_wit_25 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |->_)
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) )) ”
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |->_)
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) )) ”
).

Definition submatrix_columns_safety_wit_25_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |->_)
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition submatrix_columns_safety_wit_25_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |->_)
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((INT_MIN) <= (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) )) ”
.

Definition submatrix_columns_safety_wit_26 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k < r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((sum_2 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum_2 + retval )) ”
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k < r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((sum_2 + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum_2 + retval )) ”
).

Definition submatrix_columns_safety_wit_26_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k < r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((sum_2 + retval ) <= INT_MAX) ”
.

Definition submatrix_columns_safety_wit_26_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k < r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((INT_MIN) <= (sum_2 + retval )) ”
.

Definition submatrix_columns_safety_wit_27 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k < r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + retval ))
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition submatrix_columns_safety_wit_28 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k < r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + retval ))
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_29 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k <= r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full horizontal m 16 ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray.full dp 272 dd )
|--
  “ ((y + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition submatrix_columns_safety_wit_30 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k <= r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full horizontal m 16 ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_31 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (y >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : ((x + 1 ) <= y)) (PreH16 : (y <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition submatrix_columns_safety_wit_32 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (y >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : ((x + 1 ) <= y)) (PreH16 : (y <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_33 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (((@Zlength (@list Z)) (g)) = n)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH19 : (((@Zlength (@list Z)) (hh)) = m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_columns_safety_wit_34 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (ColumnTable g rs0 dd m 1 x )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((m + x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m + x )) ”
.

Definition submatrix_columns_safety_wit_35 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (ColumnTable g rs0 dd m 1 x )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 ((@replace_Znth Z) ((m + x )) ((Znth x vv 0)) (dd)) )
  **  (IntArray.full vertical m vv )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition submatrix_columns_safety_wit_36 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (ColumnTable g rs0 dd m 1 x )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 ((@replace_Znth Z) ((m + x )) ((Znth x vv 0)) (dd)) )
  **  (IntArray.full vertical m vv )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_37 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (ColumnTable g rs0 dd m 1 x )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition submatrix_columns_safety_wit_38 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (k <= c)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (ColumnTable g rs0 dd m k 0 )) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_columns_safety_wit_39 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (y < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y <= m)) (PreH17 : (0 <= x)) (PreH18 : (x <= m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH21 : (ColumnTable g rs0 dd m k y )) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition submatrix_columns_safety_wit_40 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (y < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y <= m)) (PreH17 : (0 <= x)) (PreH18 : (x <= m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH21 : (ColumnTable g rs0 dd m k y )) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "best" ) )) # Int  |-> 1000000)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_columns_safety_wit_41 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  “ ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) )) ”
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  “ ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) )) ”
).

Definition submatrix_columns_safety_wit_41_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  “ ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) <= INT_MAX) ”
.

Definition submatrix_columns_safety_wit_41_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  “ ((INT_MIN) <= (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) )) ”
.

Definition submatrix_columns_safety_wit_42 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
|--
  “ (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) )) ”
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
|--
  “ (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) )) ”
).

Definition submatrix_columns_safety_wit_42_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
|--
  “ (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition submatrix_columns_safety_wit_42_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
|--
  “ ((INT_MIN) <= ((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) )) ”
.

Definition submatrix_columns_safety_wit_43 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((((k - 1 ) * m ) + x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((k - 1 ) * m ) + x )) ”
.

Definition submatrix_columns_safety_wit_44 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((k - 1 ) * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k - 1 ) * m )) ”
.

Definition submatrix_columns_safety_wit_45 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((k - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k - 1 )) ”
.

Definition submatrix_columns_safety_wit_46 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_47 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) < best)) (PreH2 : (x < y)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (2 <= k)) (PreH15 : (k <= c)) (PreH16 : (0 <= y)) (PreH17 : (y < m)) (PreH18 : (0 <= x)) (PreH19 : (x <= y)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |-> (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition submatrix_columns_safety_wit_48 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) < best)) (PreH2 : (x < y)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (2 <= k)) (PreH15 : (k <= c)) (PreH16 : (0 <= y)) (PreH17 : (y < m)) (PreH18 : (0 <= x)) (PreH19 : (x <= y)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |-> (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_49 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) >= best)) (PreH2 : (x < y)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (2 <= k)) (PreH15 : (k <= c)) (PreH16 : (0 <= y)) (PreH17 : (y < m)) (PreH18 : (0 <= x)) (PreH19 : (x <= y)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |-> (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition submatrix_columns_safety_wit_50 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) >= best)) (PreH2 : (x < y)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (2 <= k)) (PreH15 : (k <= c)) (PreH16 : (0 <= y)) (PreH17 : (y < m)) (PreH18 : (0 <= x)) (PreH19 : (x <= y)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "candidate" ) )) # Int  |-> (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_51 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((k * m ) + y ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k * m ) + y )) ”
.

Definition submatrix_columns_safety_wit_52 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((k * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k * m )) ”
.

Definition submatrix_columns_safety_wit_53 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 ((@replace_Znth Z) (((k * m ) + y )) (best) (dd)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ ((y + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition submatrix_columns_safety_wit_54 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 ((@replace_Znth Z) (((k * m ) + y )) (best) (dd)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_55 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (y >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y <= m)) (PreH17 : (0 <= x)) (PreH18 : (x <= m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH21 : (ColumnTable g rs0 dd m k y )) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition submatrix_columns_safety_wit_56 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (y >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y <= m)) (PreH17 : (0 <= x)) (PreH18 : (x <= m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH21 : (ColumnTable g rs0 dd m k y )) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_57 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (k > c)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (ColumnTable g rs0 dd m k 0 )) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition submatrix_columns_safety_wit_58 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (k > c)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (ColumnTable g rs0 dd m k 0 )) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "answer" ) )) # Int  |-> 1000000)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_columns_safety_wit_59 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (k = (c + 1 ))) (PreH14 : (0 <= x)) (PreH15 : (x <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000)) (PreH18 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH19 : (ColumnAnswerMinimum dd m c x answer )) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((c * m ) + x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c * m ) + x )) ”
.

Definition submatrix_columns_safety_wit_60 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (k = (c + 1 ))) (PreH14 : (0 <= x)) (PreH15 : (x <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000)) (PreH18 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH19 : (ColumnAnswerMinimum dd m c x answer )) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((c * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c * m )) ”
.

Definition submatrix_columns_safety_wit_61 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((c * m ) + x ) dd 0) < answer)) (PreH2 : (x < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (k = (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH20 : (ColumnAnswerMinimum dd m c x answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ (((c * m ) + x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c * m ) + x )) ”
.

Definition submatrix_columns_safety_wit_62 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((c * m ) + x ) dd 0) < answer)) (PreH2 : (x < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (k = (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH20 : (ColumnAnswerMinimum dd m c x answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ ((c * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c * m )) ”
.

Definition submatrix_columns_safety_wit_63 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((c * m ) + x ) dd 0) < answer)) (PreH2 : (x < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (k = (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH20 : (ColumnAnswerMinimum dd m c x answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> (Znth ((c * m ) + x ) dd 0))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition submatrix_columns_safety_wit_64 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((c * m ) + x ) dd 0) < answer)) (PreH2 : (x < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (k = (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH20 : (ColumnAnswerMinimum dd m c x answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> (Znth ((c * m ) + x ) dd 0))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_safety_wit_65 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((c * m ) + x ) dd 0) >= answer)) (PreH2 : (x < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (k = (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH20 : (ColumnAnswerMinimum dd m c x answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition submatrix_columns_safety_wit_66 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((c * m ) + x ) dd 0) >= answer)) (PreH2 : (x < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (k = (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH20 : (ColumnAnswerMinimum dd m c x answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_columns_entail_wit_1 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (vv0: (@list Z)) (hh0: (@list (@list Z))) (dd0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (((@Zlength (@list Z)) (g)) = n)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH14 : (((@Zlength (@list Z)) (hh0)) = m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16))),
  ((( &( "x" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv0 )
  **  (IntArray2.full horizontal m 16 hh0 )
  **  (IntArray.full dp 272 dd0 )
|--
  EX (vv: (@list Z))  (hh: (@list (@list Z)))  (dd: (@list Z))  (x: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (vv0: (@list Z)) (hh0: (@list (@list Z))) (dd0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd0)) = 272)) (PreH2 : (((@Zlength Z) (vv0)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs0 )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH15 : (((@Zlength (@list Z)) (g)) = n)) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (hh0)) = m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < 0)) -> ((((Znth p vv0 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv0 0))) /\ ((Znth p vv0 0) <= 16000))) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (vv0: (@list Z)) (hh0: (@list (@list Z))) (dd0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd0)) = 272)) (PreH2 : (((@Zlength Z) (vv0)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs0 )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH15 : (((@Zlength (@list Z)) (g)) = n)) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH17 : (((@Zlength (@list Z)) (hh0)) = m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16))),
  forall (p : Z), (((0 <= p) /\ (p < 0)) -> ((((Znth p vv0 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv0 0))) /\ ((Znth p vv0 0) <= 16000)))
.

Definition submatrix_columns_entail_wit_2 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : (((@Zlength (@list Z)) (g)) = n)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH18 : (((@Zlength (@list Z)) (hh)) = m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "k" ) )) # Int  |-> 1)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z)  (k: Z)  (sum_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * (k - 1 ) )) ”
  &&  “ (sum_2 = (VerticalScore (g) (rs0) (k) (x_2))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x_2)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ ((VerticalScore (g) (rs0) (1) (x)) <= (999 * (1 - 1 ) )) ”
  &&  “ (0 <= (VerticalScore (g) (rs0) (1) (x))) ”
  &&  “ (0 = (VerticalScore (g) (rs0) (1) (x))) ”
  &&  “ (0 = (VerticalScore (g) (rs0) (1) (x))) ”
  &&  “ (0 = (VerticalScore (g) (rs0) (1) (x))) ”
  &&  “ (0 = (VerticalScore (g) (rs0) (1) (x))) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_2_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((VerticalScore (g) (rs0) (1) (x)) <= (999 * (1 - 1 ) ))
.

Definition submatrix_columns_entail_wit_2_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 <= (VerticalScore (g) (rs0) (1) (x)))
.

Definition submatrix_columns_entail_wit_2_split_goal_3 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 = (VerticalScore (g) (rs0) (1) (x)))
.

Definition submatrix_columns_entail_wit_2_split_goal_4 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 = (VerticalScore (g) (rs0) (1) (x)))
.

Definition submatrix_columns_entail_wit_2_split_goal_5 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 = (VerticalScore (g) (rs0) (1) (x)))
.

Definition submatrix_columns_entail_wit_2_split_goal_6 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 = (VerticalScore (g) (rs0) (1) (x)))
.

Definition submatrix_columns_entail_wit_3 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k <= r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "first_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z)  (k_2: Z)  (sum_3: Z)  (first_value: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < m) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 < r) ”
  &&  “ (0 <= sum_3) ”
  &&  “ (sum_3 <= (999 * (k_2 - 1 ) )) ”
  &&  “ (sum_3 = (VerticalScore (g) (rs0) (k_2) (x_2))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x_2)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ (first_value = (Znth x_2 (Znth (Znth k_2 rs0 0) g inhabitant) 0)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_3)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (k < r)) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k <= r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (((@Zlength (@list Z)) (g)) = n)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH29 : (((@Zlength (@list Z)) (hh)) = m)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  (IntArray2.full a n m g )
).

Definition submatrix_columns_entail_wit_3_split_goal_spatial :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (k < r)) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k <= r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (((@Zlength (@list Z)) (g)) = n)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH29 : (((@Zlength (@list Z)) (hh)) = m)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  (IntArray2.full a n m g )
.

Definition submatrix_columns_entail_wit_4 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + retval ))
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z)  (k_2: Z)  (sum_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < m) ”
  &&  “ (1 <= k_2) ”
  &&  “ (k_2 <= r) ”
  &&  “ (0 <= sum_3) ”
  &&  “ (sum_3 <= (999 * (k_2 - 1 ) )) ”
  &&  “ (sum_3 = (VerticalScore (g) (rs0) (k_2) (x_2))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x_2)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_3)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k < r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
|--
  “ ((VerticalScore (g) (rs0) ((k + 1 )) (x)) <= (999 * ((k + 1 ) - 1 ) )) ”
  &&  “ (0 <= (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
  &&  “ ((sum_2 + retval ) = (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
  &&  “ ((sum_2 + retval ) = (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
  &&  “ ((sum_2 + retval ) = (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
  &&  “ ((sum_2 + retval ) = (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
  &&  (IntArray2.full a n m g )
).

Definition submatrix_columns_entail_wit_4_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k < r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
|--
  “ ((VerticalScore (g) (rs0) ((k + 1 )) (x)) <= (999 * ((k + 1 ) - 1 ) )) ”
.

Definition submatrix_columns_entail_wit_4_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k < r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
|--
  “ (0 <= (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
.

Definition submatrix_columns_entail_wit_4_split_goal_3 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k < r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
|--
  “ ((sum_2 + retval ) = (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
.

Definition submatrix_columns_entail_wit_4_split_goal_4 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k < r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
|--
  “ ((sum_2 + retval ) = (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
.

Definition submatrix_columns_entail_wit_4_split_goal_5 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k < r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
|--
  “ ((sum_2 + retval ) = (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
.

Definition submatrix_columns_entail_wit_4_split_goal_6 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k < r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
|--
  “ ((sum_2 + retval ) = (VerticalScore (g) (rs0) ((k + 1 )) (x))) ”
.

Definition submatrix_columns_entail_wit_4_split_goal_spatial :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < m)) (PreH21 : (1 <= k)) (PreH22 : (k < r)) (PreH23 : (0 <= sum_2)) (PreH24 : (sum_2 <= (999 * (k - 1 ) ))) (PreH25 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH27 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
|--
  (IntArray2.full a n m g )
.

Definition submatrix_columns_entail_wit_5 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k <= r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m ((@replace_Znth Z) (x) (sum_2) (vv)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> (x + 1 ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x_2)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (rs0)) = r)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (x) (sum_2) (vv)))) = m)) (PreH4 : (k >= r)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : (1 <= k)) (PreH19 : (k <= r)) (PreH20 : (0 <= sum_2)) (PreH21 : (sum_2 <= (999 * (k - 1 ) ))) (PreH22 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (x + 1 ))) -> ((((Znth p ((@replace_Znth Z) (x) (sum_2) (vv)) 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p ((@replace_Znth Z) (x) (sum_2) (vv)) 0))) /\ ((Znth p ((@replace_Znth Z) (x) (sum_2) (vv)) 0) <= 16000))) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_5_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (rs0)) = r)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (x) (sum_2) (vv)))) = m)) (PreH4 : (k >= r)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : (1 <= k)) (PreH19 : (k <= r)) (PreH20 : (0 <= sum_2)) (PreH21 : (sum_2 <= (999 * (k - 1 ) ))) (PreH22 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), (((0 <= p) /\ (p < (x + 1 ))) -> ((((Znth p ((@replace_Znth Z) (x) (sum_2) (vv)) 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p ((@replace_Znth Z) (x) (sum_2) (vv)) 0))) /\ ((Znth p ((@replace_Znth Z) (x) (sum_2) (vv)) 0) <= 16000)))
.

Definition submatrix_columns_entail_wit_6 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : (((@Zlength (@list Z)) (g)) = n)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH18 : (((@Zlength (@list Z)) (hh)) = m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> 0)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x_2)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < 0)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_6_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < 0)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))
.

Definition submatrix_columns_entail_wit_6_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))
.

Definition submatrix_columns_entail_wit_7 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (((@Zlength (@list Z)) (g)) = n)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH19 : (((@Zlength (@list Z)) (hh)) = m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "y" ) )) # Int  |-> (x + 1 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z)  (y: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < m) ”
  &&  “ ((x_2 + 1 ) <= y) ”
  &&  “ (y <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x_2) \/ ((p = x_2) /\ (q < y)))) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < (x + 1 ))))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_7_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < (x + 1 ))))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))
.

Definition submatrix_columns_entail_wit_8 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (y < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : ((x + 1 ) <= y)) (PreH16 : (y <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z)  (y_2: Z)  (k: Z)  (sum_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < y_2) ”
  &&  “ (y_2 < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * k )) ”
  &&  “ (sum_2 = (HorizontalScore (g) (rs0) (k) (x_2) (y_2))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x_2) \/ ((p = x_2) /\ (q < y_2)))) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ ((HorizontalScore (g) (rs0) (0) (x) (y)) <= (999 * 0 )) ”
  &&  “ (0 <= (HorizontalScore (g) (rs0) (0) (x) (y))) ”
  &&  “ (0 = (HorizontalScore (g) (rs0) (0) (x) (y))) ”
  &&  “ (0 = (HorizontalScore (g) (rs0) (0) (x) (y))) ”
  &&  “ (0 = (HorizontalScore (g) (rs0) (0) (x) (y))) ”
  &&  “ (0 = (HorizontalScore (g) (rs0) (0) (x) (y))) ”
  &&  “ (0 = (HorizontalScore (g) (rs0) (0) (x) (y))) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_8_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((HorizontalScore (g) (rs0) (0) (x) (y)) <= (999 * 0 ))
.

Definition submatrix_columns_entail_wit_8_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 <= (HorizontalScore (g) (rs0) (0) (x) (y)))
.

Definition submatrix_columns_entail_wit_8_split_goal_3 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 = (HorizontalScore (g) (rs0) (0) (x) (y)))
.

Definition submatrix_columns_entail_wit_8_split_goal_4 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 = (HorizontalScore (g) (rs0) (0) (x) (y)))
.

Definition submatrix_columns_entail_wit_8_split_goal_5 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 = (HorizontalScore (g) (rs0) (0) (x) (y)))
.

Definition submatrix_columns_entail_wit_8_split_goal_6 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 = (HorizontalScore (g) (rs0) (0) (x) (y)))
.

Definition submatrix_columns_entail_wit_8_split_goal_7 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 = (HorizontalScore (g) (rs0) (0) (x) (y)))
.

Definition submatrix_columns_entail_wit_9 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k <= r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "first_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z)  (y_2: Z)  (k_2: Z)  (sum_3: Z)  (first_value: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < y_2) ”
  &&  “ (y_2 < m) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 < r) ”
  &&  “ (0 <= sum_3) ”
  &&  “ (sum_3 <= (999 * k_2 )) ”
  &&  “ (sum_3 = (HorizontalScore (g) (rs0) (k_2) (x_2) (y_2))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x_2) \/ ((p = x_2) /\ (q < y_2)))) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (first_value = (Znth x_2 (Znth (Znth k_2 rs0 0) g inhabitant) 0)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_3)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (k < r)) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k <= r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  (IntArray2.full a n m g )
).

Definition submatrix_columns_entail_wit_9_split_goal_spatial :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (k < r)) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k <= r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  (IntArray2.full a n m g )
.

Definition submatrix_columns_entail_wit_10 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k < r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "sum" ) )) # Int  |-> (sum_2 + retval ))
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z)  (y_2: Z)  (k_2: Z)  (sum_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < y_2) ”
  &&  “ (y_2 < m) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= r) ”
  &&  “ (0 <= sum_3) ”
  &&  “ (sum_3 <= (999 * k_2 )) ”
  &&  “ (sum_3 = (HorizontalScore (g) (rs0) (k_2) (x_2) (y_2))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x_2) \/ ((p = x_2) /\ (q < y_2)))) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "sum" ) )) # Int  |-> sum_3)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k < r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH30 : (((@Zlength (@list Z)) (g)) = n)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH32 : (((@Zlength (@list Z)) (hh)) = m)) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  “ ((HorizontalScore (g) (rs0) ((k + 1 )) (x) (y)) <= (999 * (k + 1 ) )) ”
  &&  “ (0 <= (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
  &&  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
  &&  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
  &&  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
  &&  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
  &&  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
  &&  (IntArray2.full a n m g )
).

Definition submatrix_columns_entail_wit_10_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k < r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH30 : (((@Zlength (@list Z)) (g)) = n)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH32 : (((@Zlength (@list Z)) (hh)) = m)) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  “ ((HorizontalScore (g) (rs0) ((k + 1 )) (x) (y)) <= (999 * (k + 1 ) )) ”
.

Definition submatrix_columns_entail_wit_10_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k < r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH30 : (((@Zlength (@list Z)) (g)) = n)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH32 : (((@Zlength (@list Z)) (hh)) = m)) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  “ (0 <= (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
.

Definition submatrix_columns_entail_wit_10_split_goal_3 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k < r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH30 : (((@Zlength (@list Z)) (g)) = n)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH32 : (((@Zlength (@list Z)) (hh)) = m)) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
.

Definition submatrix_columns_entail_wit_10_split_goal_4 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k < r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH30 : (((@Zlength (@list Z)) (g)) = n)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH32 : (((@Zlength (@list Z)) (hh)) = m)) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
.

Definition submatrix_columns_entail_wit_10_split_goal_5 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k < r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH30 : (((@Zlength (@list Z)) (g)) = n)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH32 : (((@Zlength (@list Z)) (hh)) = m)) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
.

Definition submatrix_columns_entail_wit_10_split_goal_6 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k < r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH30 : (((@Zlength (@list Z)) (g)) = n)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH32 : (((@Zlength (@list Z)) (hh)) = m)) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
.

Definition submatrix_columns_entail_wit_10_split_goal_7 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k < r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH30 : (((@Zlength (@list Z)) (g)) = n)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH32 : (((@Zlength (@list Z)) (hh)) = m)) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  “ ((sum_2 + retval ) = (HorizontalScore (g) (rs0) ((k + 1 )) (x) (y))) ”
.

Definition submatrix_columns_entail_wit_10_split_goal_spatial :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) ((Znth (Znth k rs0 0) g inhabitant))) = (m - 0 ))) (PreH4 : (((@Zlength Z) (dd)) = 272)) (PreH5 : (((@Zlength Z) (vv)) = m)) (PreH6 : (((@Zlength Z) (rs0)) = r)) (PreH7 : (retval = (Zabs ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))))) (PreH8 : (1 <= n)) (PreH9 : (n <= 16)) (PreH10 : (1 <= m)) (PreH11 : (m <= 16)) (PreH12 : (1 <= r)) (PreH13 : (r <= n)) (PreH14 : (1 <= c)) (PreH15 : (c <= m)) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH17 : (mono_inc rs0 )) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH19 : (0 <= x)) (PreH20 : (x < y)) (PreH21 : (y < m)) (PreH22 : (0 <= k)) (PreH23 : (k < r)) (PreH24 : (0 <= sum_2)) (PreH25 : (sum_2 <= (999 * k ))) (PreH26 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH28 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH29 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH30 : (((@Zlength (@list Z)) (g)) = n)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH32 : (((@Zlength (@list Z)) (hh)) = m)) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
|--
  (IntArray2.full a n m g )
.

Definition submatrix_columns_entail_wit_11 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k <= r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full horizontal m 16 ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> (y + 1 ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z)  (y_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < m) ”
  &&  “ ((x_2 + 1 ) <= y_2) ”
  &&  “ (y_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x_2) \/ ((p = x_2) /\ (q < y_2)))) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (k >= r)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < y)) (PreH18 : (y < m)) (PreH19 : (0 <= k)) (PreH20 : (k <= r)) (PreH21 : (0 <= sum_2)) (PreH22 : (sum_2 <= (999 * k ))) (PreH23 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH25 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) inhabitant))) = 16)) ”
  &&  “ (((@Zlength (@list Z)) (((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)))) = m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < (y + 1 ))))) -> ((((Znth q (Znth p ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) inhabitant) 0))) /\ ((Znth q (Znth p ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) inhabitant) 0) <= 16000))) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_11_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (k >= r)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < y)) (PreH18 : (y < m)) (PreH19 : (0 <= k)) (PreH20 : (k <= r)) (PreH21 : (0 <= sum_2)) (PreH22 : (sum_2 <= (999 * k ))) (PreH23 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH25 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) inhabitant))) = 16))
.

Definition submatrix_columns_entail_wit_11_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (k >= r)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < y)) (PreH18 : (y < m)) (PreH19 : (0 <= k)) (PreH20 : (k <= r)) (PreH21 : (0 <= sum_2)) (PreH22 : (sum_2 <= (999 * k ))) (PreH23 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH25 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((@Zlength (@list Z)) (((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)))) = m)
.

Definition submatrix_columns_entail_wit_11_split_goal_3 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (k >= r)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < y)) (PreH18 : (y < m)) (PreH19 : (0 <= k)) (PreH20 : (k <= r)) (PreH21 : (0 <= sum_2)) (PreH22 : (sum_2 <= (999 * k ))) (PreH23 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH25 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < (y + 1 ))))) -> ((((Znth q (Znth p ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) inhabitant) 0))) /\ ((Znth q (Znth p ((@replace_Znth (@list Z)) (x) (((@replace_Znth Z) (y) (sum_2) ((Znth x hh inhabitant)))) (hh)) inhabitant) 0) <= 16000)))
.

Definition submatrix_columns_entail_wit_12 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (y >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : ((x + 1 ) <= y)) (PreH16 : (y <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (((@Zlength (@list Z)) (g)) = n)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH21 : (((@Zlength (@list Z)) (hh)) = m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> (x + 1 ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x_2)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < (x + 1 ))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_12_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x < m)) (PreH18 : ((x + 1 ) <= y)) (PreH19 : (y <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < (x + 1 ))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))
.

Definition submatrix_columns_entail_wit_13 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (((@Zlength (@list Z)) (g)) = n)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH19 : (((@Zlength (@list Z)) (hh)) = m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> 0)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd_2 m 1 x_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnTable g rs0 dd m 1 0 ) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_13_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnTable g rs0 dd m 1 0 )
.

Definition submatrix_columns_entail_wit_13_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ (p < x)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))
.

Definition submatrix_columns_entail_wit_14 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (ColumnTable g rs0 dd m 1 x )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 ((@replace_Znth Z) ((m + x )) ((Znth x vv 0)) (dd)) )
  **  (IntArray.full vertical m vv )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> (x + 1 ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (x_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd_2 m 1 x_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs0)) = r)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((m + x )) ((Znth x vv 0)) (dd)))) = 272)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH20 : (ColumnTable g rs0 dd m 1 x )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnTable g rs0 ((@replace_Znth Z) ((m + x )) ((Znth x vv 0)) (dd)) m 1 (x + 1 ) ) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_14_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs0)) = r)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) ((m + x )) ((Znth x vv 0)) (dd)))) = 272)) (PreH4 : (x < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH20 : (ColumnTable g rs0 dd m 1 x )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnTable g rs0 ((@replace_Znth Z) ((m + x )) ((Znth x vv 0)) (dd)) m 1 (x + 1 ) )
.

Definition submatrix_columns_entail_wit_15 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (ColumnTable g rs0 dd m 1 x )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "k" ) )) # Int  |-> 2)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k: Z)  (x_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= (c + 1 )) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd_2 m k 0 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH20 : (ColumnTable g rs0 dd m 1 x )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnTable g rs0 dd m 2 0 ) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_15_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (0 <= x)) (PreH17 : (x <= m)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH19 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH20 : (ColumnTable g rs0 dd m 1 x )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnTable g rs0 dd m 2 0 )
.

Definition submatrix_columns_entail_wit_16 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (k <= c)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (ColumnTable g rs0 dd m k 0 )) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "y" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (y: Z)  (x_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k_2) ”
  &&  “ (k_2 <= c) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= m) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd_2 m k_2 y ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
.

Definition submatrix_columns_entail_wit_17 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (y < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y <= m)) (PreH17 : (0 <= x)) (PreH18 : (x <= m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH21 : (ColumnTable g rs0 dd m k y )) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "best" ) )) # Int  |-> 1000000)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> 0)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (y_2: Z)  (x_2: Z)  (best: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k_2) ”
  &&  “ (k_2 <= c) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 < m) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= y_2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd_2 m k_2 y_2 ) ”
  &&  “ (ColumnPredecessorMinimum g rs0 dd_2 m k_2 y_2 x_2 best ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (2 <= k)) (PreH17 : (k <= c)) (PreH18 : (0 <= y)) (PreH19 : (y <= m)) (PreH20 : (0 <= x)) (PreH21 : (x <= m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnPredecessorMinimum g rs0 dd m k y 0 1000000 ) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_17_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y < m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (2 <= k)) (PreH17 : (k <= c)) (PreH18 : (0 <= y)) (PreH19 : (y <= m)) (PreH20 : (0 <= x)) (PreH21 : (x <= m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnPredecessorMinimum g rs0 dd m k y 0 1000000 )
.

Definition submatrix_columns_entail_wit_18_1 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) < best)) (PreH2 : (x < y)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (2 <= k)) (PreH15 : (k <= c)) (PreH16 : (0 <= y)) (PreH17 : (y < m)) (PreH18 : (0 <= x)) (PreH19 : (x <= y)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> (x + 1 ))
  **  ((( &( "best" ) )) # Int  |-> (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (y_2: Z)  (x_2: Z)  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k_2) ”
  &&  “ (k_2 <= c) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 < m) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= y_2) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= 1000000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd_2 m k_2 y_2 ) ”
  &&  “ (ColumnPredecessorMinimum g rs0 dd_2 m k_2 y_2 x_2 best_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs0)) = r)) (PreH2 : (((@Zlength Z) (dd)) = 272)) (PreH3 : (((@Zlength Z) (vv)) = m)) (PreH4 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) < best)) (PreH5 : (x < y)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (2 <= k)) (PreH18 : (k <= c)) (PreH19 : (0 <= y)) (PreH20 : (y < m)) (PreH21 : (0 <= x)) (PreH22 : (x <= y)) (PreH23 : (0 <= best)) (PreH24 : (best <= 1000000)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH26 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH27 : (ColumnTable g rs0 dd m k y )) (PreH28 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnPredecessorMinimum g rs0 dd m k y (x + 1 ) (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) ) ”
  &&  “ (0 <= (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) )) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_18_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs0)) = r)) (PreH2 : (((@Zlength Z) (dd)) = 272)) (PreH3 : (((@Zlength Z) (vv)) = m)) (PreH4 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) < best)) (PreH5 : (x < y)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (2 <= k)) (PreH18 : (k <= c)) (PreH19 : (0 <= y)) (PreH20 : (y < m)) (PreH21 : (0 <= x)) (PreH22 : (x <= y)) (PreH23 : (0 <= best)) (PreH24 : (best <= 1000000)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH26 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH27 : (ColumnTable g rs0 dd m k y )) (PreH28 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnPredecessorMinimum g rs0 dd m k y (x + 1 ) (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) )
.

Definition submatrix_columns_entail_wit_18_1_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs0)) = r)) (PreH2 : (((@Zlength Z) (dd)) = 272)) (PreH3 : (((@Zlength Z) (vv)) = m)) (PreH4 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) < best)) (PreH5 : (x < y)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (2 <= k)) (PreH18 : (k <= c)) (PreH19 : (0 <= y)) (PreH20 : (y < m)) (PreH21 : (0 <= x)) (PreH22 : (x <= y)) (PreH23 : (0 <= best)) (PreH24 : (best <= 1000000)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH26 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH27 : (ColumnTable g rs0 dd m k y )) (PreH28 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 <= (((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ))
.

Definition submatrix_columns_entail_wit_18_2 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) >= best)) (PreH2 : (x < y)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (2 <= k)) (PreH15 : (k <= c)) (PreH16 : (0 <= y)) (PreH17 : (y < m)) (PreH18 : (0 <= x)) (PreH19 : (x <= y)) (PreH20 : (0 <= best)) (PreH21 : (best <= 1000000)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> (x + 1 ))
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (y_2: Z)  (x_2: Z)  (best_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k_2) ”
  &&  “ (k_2 <= c) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 < m) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= y_2) ”
  &&  “ (0 <= best_2) ”
  &&  “ (best_2 <= 1000000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd_2 m k_2 y_2 ) ”
  &&  “ (ColumnPredecessorMinimum g rs0 dd_2 m k_2 y_2 x_2 best_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs0)) = r)) (PreH2 : (((@Zlength Z) (dd)) = 272)) (PreH3 : (((@Zlength Z) (vv)) = m)) (PreH4 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) >= best)) (PreH5 : (x < y)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (2 <= k)) (PreH18 : (k <= c)) (PreH19 : (0 <= y)) (PreH20 : (y < m)) (PreH21 : (0 <= x)) (PreH22 : (x <= y)) (PreH23 : (0 <= best)) (PreH24 : (best <= 1000000)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH26 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH27 : (ColumnTable g rs0 dd m k y )) (PreH28 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnPredecessorMinimum g rs0 dd m k y (x + 1 ) best ) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_18_2_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs0)) = r)) (PreH2 : (((@Zlength Z) (dd)) = 272)) (PreH3 : (((@Zlength Z) (vv)) = m)) (PreH4 : ((((Znth (((k - 1 ) * m ) + x ) dd 0) + ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)) ) + (Znth y vv 0) ) >= best)) (PreH5 : (x < y)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (2 <= k)) (PreH18 : (k <= c)) (PreH19 : (0 <= y)) (PreH20 : (y < m)) (PreH21 : (0 <= x)) (PreH22 : (x <= y)) (PreH23 : (0 <= best)) (PreH24 : (best <= 1000000)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH26 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH27 : (ColumnTable g rs0 dd m k y )) (PreH28 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnPredecessorMinimum g rs0 dd m k y (x + 1 ) best )
.

Definition submatrix_columns_entail_wit_19 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 ((@replace_Znth Z) (((k * m ) + y )) (best) (dd)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> (y + 1 ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (y_2: Z)  (x_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k_2) ”
  &&  “ (k_2 <= c) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 <= m) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd_2 m k_2 y_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (vv)) = m)) (PreH2 : (((@Zlength Z) (rs0)) = r)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (((k * m ) + y )) (best) (dd)))) = 272)) (PreH4 : (x >= y)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (2 <= k)) (PreH17 : (k <= c)) (PreH18 : (0 <= y)) (PreH19 : (y < m)) (PreH20 : (0 <= x)) (PreH21 : (x <= y)) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH25 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH26 : (ColumnTable g rs0 dd m k y )) (PreH27 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnTable g rs0 ((@replace_Znth Z) (((k * m ) + y )) (best) (dd)) m k (y + 1 ) ) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_19_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (vv)) = m)) (PreH2 : (((@Zlength Z) (rs0)) = r)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (((k * m ) + y )) (best) (dd)))) = 272)) (PreH4 : (x >= y)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (2 <= k)) (PreH17 : (k <= c)) (PreH18 : (0 <= y)) (PreH19 : (y < m)) (PreH20 : (0 <= x)) (PreH21 : (x <= y)) (PreH22 : (0 <= best)) (PreH23 : (best <= 1000000)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH25 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH26 : (ColumnTable g rs0 dd m k y )) (PreH27 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnTable g rs0 ((@replace_Znth Z) (((k * m ) + y )) (best) (dd)) m k (y + 1 ) )
.

Definition submatrix_columns_entail_wit_20 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (y >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y <= m)) (PreH17 : (0 <= x)) (PreH18 : (x <= m)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH21 : (ColumnTable g rs0 dd m k y )) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (x_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k_2) ”
  &&  “ (k_2 <= (c + 1 )) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv_2 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv_2 0))) /\ ((Znth p vv_2 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh_2 inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh_2 inhabitant) 0))) /\ ((Znth q (Znth p hh_2 inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd_2 m k_2 0 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (2 <= k)) (PreH17 : (k <= c)) (PreH18 : (0 <= y)) (PreH19 : (y <= m)) (PreH20 : (0 <= x)) (PreH21 : (x <= m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnTable g rs0 dd m (k + 1 ) 0 ) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_20_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (y >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (2 <= k)) (PreH17 : (k <= c)) (PreH18 : (0 <= y)) (PreH19 : (y <= m)) (PreH20 : (0 <= x)) (PreH21 : (x <= m)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH23 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH24 : (ColumnTable g rs0 dd m k y )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnTable g rs0 dd m (k + 1 ) 0 )
.

Definition submatrix_columns_entail_wit_21 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (k > c)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH18 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH19 : (ColumnTable g rs0 dd m k 0 )) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "answer" ) )) # Int  |-> 1000000)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> 0)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (x_2: Z)  (answer: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (k_2 = (c + 1 )) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (ColumnTable g rs0 dd_2 m (c + 1 ) 0 ) ”
  &&  “ (ColumnAnswerMinimum dd_2 m c x_2 answer ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (k > c)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (2 <= k)) (PreH17 : (k <= (c + 1 ))) (PreH18 : (0 <= x)) (PreH19 : (x <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (ColumnTable g rs0 dd m k 0 )) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnAnswerMinimum dd m c 0 1000000 ) ”
  &&  “ (ColumnTable g rs0 dd m (c + 1 ) 0 ) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_21_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (k > c)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (2 <= k)) (PreH17 : (k <= (c + 1 ))) (PreH18 : (0 <= x)) (PreH19 : (x <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (ColumnTable g rs0 dd m k 0 )) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnAnswerMinimum dd m c 0 1000000 )
.

Definition submatrix_columns_entail_wit_21_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (k > c)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (2 <= k)) (PreH17 : (k <= (c + 1 ))) (PreH18 : (0 <= x)) (PreH19 : (x <= m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (ColumnTable g rs0 dd m k 0 )) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnTable g rs0 dd m (c + 1 ) 0 )
.

Definition submatrix_columns_entail_wit_22_1 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((c * m ) + x ) dd 0) < answer)) (PreH2 : (x < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (k = (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH20 : (ColumnAnswerMinimum dd m c x answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> (x + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> (Znth ((c * m ) + x ) dd 0))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (x_2: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (k_2 = (c + 1 )) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (ColumnTable g rs0 dd_2 m (c + 1 ) 0 ) ”
  &&  “ (ColumnAnswerMinimum dd_2 m c x_2 answer_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (vv)) = m)) (PreH2 : (((@Zlength Z) (rs0)) = r)) (PreH3 : (((@Zlength Z) (dd)) = 272)) (PreH4 : ((Znth ((c * m ) + x ) dd 0) < answer)) (PreH5 : (x < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (k = (c + 1 ))) (PreH18 : (0 <= x)) (PreH19 : (x <= m)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH23 : (ColumnAnswerMinimum dd m c x answer )) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnAnswerMinimum dd m c (x + 1 ) (Znth ((c * m ) + x ) dd 0) ) ”
  &&  “ (0 <= (Znth ((c * m ) + x ) dd 0)) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_22_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (vv)) = m)) (PreH2 : (((@Zlength Z) (rs0)) = r)) (PreH3 : (((@Zlength Z) (dd)) = 272)) (PreH4 : ((Znth ((c * m ) + x ) dd 0) < answer)) (PreH5 : (x < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (k = (c + 1 ))) (PreH18 : (0 <= x)) (PreH19 : (x <= m)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH23 : (ColumnAnswerMinimum dd m c x answer )) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnAnswerMinimum dd m c (x + 1 ) (Znth ((c * m ) + x ) dd 0) )
.

Definition submatrix_columns_entail_wit_22_1_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (vv)) = m)) (PreH2 : (((@Zlength Z) (rs0)) = r)) (PreH3 : (((@Zlength Z) (dd)) = 272)) (PreH4 : ((Znth ((c * m ) + x ) dd 0) < answer)) (PreH5 : (x < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (k = (c + 1 ))) (PreH18 : (0 <= x)) (PreH19 : (x <= m)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH23 : (ColumnAnswerMinimum dd m c x answer )) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (0 <= (Znth ((c * m ) + x ) dd 0))
.

Definition submatrix_columns_entail_wit_22_2 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((c * m ) + x ) dd 0) >= answer)) (PreH2 : (x < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (k = (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH20 : (ColumnAnswerMinimum dd m c x answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> (x + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (x_2: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (k_2 = (c + 1 )) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= m) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (ColumnTable g rs0 dd_2 m (c + 1 ) 0 ) ”
  &&  “ (ColumnAnswerMinimum dd_2 m c x_2 answer_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (vv)) = m)) (PreH2 : (((@Zlength Z) (rs0)) = r)) (PreH3 : (((@Zlength Z) (dd)) = 272)) (PreH4 : ((Znth ((c * m ) + x ) dd 0) >= answer)) (PreH5 : (x < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (k = (c + 1 ))) (PreH18 : (0 <= x)) (PreH19 : (x <= m)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH23 : (ColumnAnswerMinimum dd m c x answer )) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (ColumnAnswerMinimum dd m c (x + 1 ) answer ) ”
  &&  emp
).

Definition submatrix_columns_entail_wit_22_2_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (vv)) = m)) (PreH2 : (((@Zlength Z) (rs0)) = r)) (PreH3 : (((@Zlength Z) (dd)) = 272)) (PreH4 : ((Znth ((c * m ) + x ) dd 0) >= answer)) (PreH5 : (x < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs0 )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH17 : (k = (c + 1 ))) (PreH18 : (0 <= x)) (PreH19 : (x <= m)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH23 : (ColumnAnswerMinimum dd m c x answer )) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnAnswerMinimum dd m c (x + 1 ) answer )
.

Definition submatrix_columns_return_wit_1 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (k = (c + 1 ))) (PreH14 : (0 <= x)) (PreH15 : (x <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000)) (PreH18 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH19 : (ColumnAnswerMinimum dd m c x answer )) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z)) ,
  “ (ColumnsMinimum g rs0 m c answer ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 480000) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (k = (c + 1 ))) (PreH17 : (0 <= x)) (PreH18 : (x <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000)) (PreH21 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH22 : (ColumnAnswerMinimum dd m c x answer )) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (answer <= 480000) ”
  &&  “ (ColumnsMinimum g rs0 m c answer ) ”
  &&  emp
).

Definition submatrix_columns_return_wit_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (k = (c + 1 ))) (PreH17 : (0 <= x)) (PreH18 : (x <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000)) (PreH21 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH22 : (ColumnAnswerMinimum dd m c x answer )) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (answer <= 480000)
.

Definition submatrix_columns_return_wit_1_split_goal_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (x >= m)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs0 )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH16 : (k = (c + 1 ))) (PreH17 : (0 <= x)) (PreH18 : (x <= m)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000)) (PreH21 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH22 : (ColumnAnswerMinimum dd m c x answer )) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (ColumnsMinimum g rs0 m c answer )
.

Definition submatrix_columns_partial_solve_wit_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k <= r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (k < r) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * (k - 1 ) )) ”
  &&  “ (sum_2 = (VerticalScore (g) (rs0) (k) (x))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + (k * sizeof(INT)))) # Int  |-> (Znth k rs0 0))
  **  (IntArray.missing_i rows k 0 r rs0 )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_2 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k <= r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (k < r) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * (k - 1 ) )) ”
  &&  “ (sum_2 = (VerticalScore (g) (rs0) (k) (x))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((a + ((((Znth k rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_3 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k < r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * (k - 1 ) )) ”
  &&  “ (sum_2 = (VerticalScore (g) (rs0) (k) (x))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + ((k - 1 ) * sizeof(INT)))) # Int  |-> (Znth (k - 1 ) rs0 0))
  **  (IntArray.missing_i rows (k - 1 ) 0 r rs0 )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_4 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k < r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * (k - 1 ) )) ”
  &&  “ (sum_2 = (VerticalScore (g) (rs0) (k) (x))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_5_pure :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ (INT_MIN < (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) )) ”
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_value <= INT_MAX)) (PreH2 : (sum_2 <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (x <= INT_MAX)) (PreH5 : (c <= INT_MAX)) (PreH6 : (r <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH10 : ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ) <= INT_MAX)) (PreH11 : (first_value >= INT_MIN)) (PreH12 : (sum_2 >= INT_MIN)) (PreH13 : (k >= INT_MIN)) (PreH14 : (x >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (r >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH20 : ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ) >= INT_MIN)) (PreH21 : (1 <= n)) (PreH22 : (n <= 16)) (PreH23 : (1 <= m)) (PreH24 : (m <= 16)) (PreH25 : (1 <= r)) (PreH26 : (r <= n)) (PreH27 : (1 <= c)) (PreH28 : (c <= m)) (PreH29 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH30 : (mono_inc rs0 )) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH32 : (0 <= x)) (PreH33 : (x < m)) (PreH34 : (1 <= k)) (PreH35 : (k < r)) (PreH36 : (0 <= sum_2)) (PreH37 : (sum_2 <= (999 * (k - 1 ) ))) (PreH38 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH39 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH40 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH41 : (((@Zlength (@list Z)) (g)) = n)) (PreH42 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH43 : (((@Zlength (@list Z)) (hh)) = m)) (PreH44 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (INT_MIN < (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) )) ”
).

Definition submatrix_columns_partial_solve_wit_5_pure_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_value <= INT_MAX)) (PreH2 : (sum_2 <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (x <= INT_MAX)) (PreH5 : (c <= INT_MAX)) (PreH6 : (r <= INT_MAX)) (PreH7 : (m <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH10 : ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ) <= INT_MAX)) (PreH11 : (first_value >= INT_MIN)) (PreH12 : (sum_2 >= INT_MIN)) (PreH13 : (k >= INT_MIN)) (PreH14 : (x >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (r >= INT_MIN)) (PreH17 : (m >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : (((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH20 : ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ) >= INT_MIN)) (PreH21 : (1 <= n)) (PreH22 : (n <= 16)) (PreH23 : (1 <= m)) (PreH24 : (m <= 16)) (PreH25 : (1 <= r)) (PreH26 : (r <= n)) (PreH27 : (1 <= c)) (PreH28 : (c <= m)) (PreH29 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH30 : (mono_inc rs0 )) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH32 : (0 <= x)) (PreH33 : (x < m)) (PreH34 : (1 <= k)) (PreH35 : (k < r)) (PreH36 : (0 <= sum_2)) (PreH37 : (sum_2 <= (999 * (k - 1 ) ))) (PreH38 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH39 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH40 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH41 : (((@Zlength (@list Z)) (g)) = n)) (PreH42 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH43 : (((@Zlength (@list Z)) (hh)) = m)) (PreH44 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (INT_MIN < (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) )) ”
.

Definition submatrix_columns_partial_solve_wit_5_aux :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < m)) (PreH14 : (1 <= k)) (PreH15 : (k < r)) (PreH16 : (0 <= sum_2)) (PreH17 : (sum_2 <= (999 * (k - 1 ) ))) (PreH18 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH20 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (INT_MIN < (first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) )) ”
  &&  “ ((first_value - ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k < r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * (k - 1 ) )) ”
  &&  “ (sum_2 = (VerticalScore (g) (rs0) (k) (x))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((a + ((((Znth (k - 1 ) rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth (k - 1 ) rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth (k - 1 ) rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth (k - 1 ) rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth (k - 1 ) rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_5 := submatrix_columns_partial_solve_wit_5_pure -> submatrix_columns_partial_solve_wit_5_aux.

Definition submatrix_columns_partial_solve_wit_6 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < m)) (PreH15 : (1 <= k)) (PreH16 : (k <= r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * (k - 1 ) ))) (PreH19 : (sum_2 = (VerticalScore (g) (rs0) (k) (x)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (k >= r) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < m) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * (k - 1 ) )) ”
  &&  “ (sum_2 = (VerticalScore (g) (rs0) (k) (x))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < x)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((vertical + (x * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i vertical x 0 m vv )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_7 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k <= r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (k < r) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * k )) ”
  &&  “ (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + (k * sizeof(INT)))) # Int  |-> (Znth k rs0 0))
  **  (IntArray.missing_i rows k 0 r rs0 )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_8 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k <= r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (k < r) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * k )) ”
  &&  “ (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((a + ((((Znth k rs0 0) * m ) + x ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (x) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) x 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_9 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k < r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * k )) ”
  &&  “ (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + (k * sizeof(INT)))) # Int  |-> (Znth k rs0 0))
  **  (IntArray.missing_i rows k 0 r rs0 )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_10 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs0 )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k < r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * k )) ”
  &&  “ (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_11_pure :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ (INT_MIN < (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) )) ”
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_value <= INT_MAX)) (PreH2 : (sum_2 <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (x <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (r <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH11 : ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ) <= INT_MAX)) (PreH12 : (first_value >= INT_MIN)) (PreH13 : (sum_2 >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (y >= INT_MIN)) (PreH16 : (x >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (r >= INT_MIN)) (PreH19 : (m >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH22 : ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ) >= INT_MIN)) (PreH23 : (1 <= n)) (PreH24 : (n <= 16)) (PreH25 : (1 <= m)) (PreH26 : (m <= 16)) (PreH27 : (1 <= r)) (PreH28 : (r <= n)) (PreH29 : (1 <= c)) (PreH30 : (c <= m)) (PreH31 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH32 : (mono_inc rs0 )) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH34 : (0 <= x)) (PreH35 : (x < y)) (PreH36 : (y < m)) (PreH37 : (0 <= k)) (PreH38 : (k < r)) (PreH39 : (0 <= sum_2)) (PreH40 : (sum_2 <= (999 * k ))) (PreH41 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH42 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH43 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH44 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH45 : (((@Zlength (@list Z)) (g)) = n)) (PreH46 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH47 : (((@Zlength (@list Z)) (hh)) = m)) (PreH48 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (INT_MIN < (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) )) ”
).

Definition submatrix_columns_partial_solve_wit_11_pure_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (first_value <= INT_MAX)) (PreH2 : (sum_2 <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (y <= INT_MAX)) (PreH5 : (x <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (r <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) <= INT_MAX)) (PreH11 : ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ) <= INT_MAX)) (PreH12 : (first_value >= INT_MIN)) (PreH13 : (sum_2 >= INT_MIN)) (PreH14 : (k >= INT_MIN)) (PreH15 : (y >= INT_MIN)) (PreH16 : (x >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (r >= INT_MIN)) (PreH19 : (m >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : (((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) >= INT_MIN)) (PreH22 : ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ) >= INT_MIN)) (PreH23 : (1 <= n)) (PreH24 : (n <= 16)) (PreH25 : (1 <= m)) (PreH26 : (m <= 16)) (PreH27 : (1 <= r)) (PreH28 : (r <= n)) (PreH29 : (1 <= c)) (PreH30 : (c <= m)) (PreH31 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH32 : (mono_inc rs0 )) (PreH33 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH34 : (0 <= x)) (PreH35 : (x < y)) (PreH36 : (y < m)) (PreH37 : (0 <= k)) (PreH38 : (k < r)) (PreH39 : (0 <= sum_2)) (PreH40 : (sum_2 <= (999 * k ))) (PreH41 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH42 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH43 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH44 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH45 : (((@Zlength (@list Z)) (g)) = n)) (PreH46 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH47 : (((@Zlength (@list Z)) (hh)) = m)) (PreH48 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "d" ) )) # Int  |-> (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ))
  **  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  ((( &( "second_value" ) )) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "sum" ) )) # Int  |-> sum_2)
  **  ((( &( "first_value" ) )) # Int  |-> first_value)
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (INT_MIN < (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) )) ”
.

Definition submatrix_columns_partial_solve_wit_11_aux :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z) (first_value: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs0 )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH12 : (0 <= x)) (PreH13 : (x < y)) (PreH14 : (y < m)) (PreH15 : (0 <= k)) (PreH16 : (k < r)) (PreH17 : (0 <= sum_2)) (PreH18 : (sum_2 <= (999 * k ))) (PreH19 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH22 : (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (INT_MIN < (first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) )) ”
  &&  “ ((first_value - ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k < r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * k )) ”
  &&  “ (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (first_value = (Znth x (Znth (Znth k rs0 0) g inhabitant) 0)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((a + ((((Znth k rs0 0) * m ) + y ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth (Znth k rs0 0) g inhabitant)) (0)))
  **  (IntArray.missing_i (a + (((Znth k rs0 0) * m ) * sizeof(INT))) y 0 m (Znth (Znth k rs0 0) g inhabitant) )
  **  (IntArray2.missing_i a (Znth k rs0 0) 0 n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_11 := submatrix_columns_partial_solve_wit_11_pure -> submatrix_columns_partial_solve_wit_11_aux.

Definition submatrix_columns_partial_solve_wit_12 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z) (y: Z) (k: Z) (sum_2: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x < y)) (PreH15 : (y < m)) (PreH16 : (0 <= k)) (PreH17 : (k <= r)) (PreH18 : (0 <= sum_2)) (PreH19 : (sum_2 <= (999 * k ))) (PreH20 : (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y)))) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (k >= r) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x < y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= r) ”
  &&  “ (0 <= sum_2) ”
  &&  “ (sum_2 <= (999 * k )) ”
  &&  “ (sum_2 = (HorizontalScore (g) (rs0) (k) (x) (y))) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < q)) /\ (q < m)) /\ ((p < x) \/ ((p = x) /\ (q < y)))) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  ((((horizontal + (x * (16 * sizeof(INT)))) + (y * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (horizontal + (x * (16 * sizeof(INT)))) y 0 16 (Znth x hh inhabitant) )
  **  (IntArray2.missing_i horizontal x 0 m 16 hh )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_13 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (ColumnTable g rs0 dd m 1 x )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (x < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd m 1 x ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((vertical + (x * sizeof(INT)))) # Int  |-> (Znth x vv 0))
  **  (IntArray.missing_i vertical x 0 m vv )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_columns_partial_solve_wit_14 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (x: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (0 <= x)) (PreH14 : (x <= m)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH16 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH17 : (ColumnTable g rs0 dd m 1 x )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full vertical m vv )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (x < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd m 1 x ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((dp + ((m + x ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dp (m + x ) 0 272 dd )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray2.full horizontal m 16 hh )
.

Definition submatrix_columns_partial_solve_wit_15 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (x < y) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd m k y ) ”
  &&  “ (ColumnPredecessorMinimum g rs0 dd m k y x best ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((dp + ((((k - 1 ) * m ) + x ) * sizeof(INT)))) # Int  |-> (Znth (((k - 1 ) * m ) + x ) dd 0))
  **  (IntArray.missing_i dp (((k - 1 ) * m ) + x ) 0 272 dd )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
.

Definition submatrix_columns_partial_solve_wit_16 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ (x < y) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd m k y ) ”
  &&  “ (ColumnPredecessorMinimum g rs0 dd m k y x best ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  ((((horizontal + (x * (16 * sizeof(INT)))) + (y * sizeof(INT)))) # Int  |-> ((@Znth Z) (y) ((Znth x hh inhabitant)) (0)))
  **  (IntArray.missing_i (horizontal + (x * (16 * sizeof(INT)))) y 0 16 (Znth x hh inhabitant) )
  **  (IntArray2.missing_i horizontal x 0 m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
.

Definition submatrix_columns_partial_solve_wit_17 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x < y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
|--
  “ (x < y) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd m k y ) ”
  &&  “ (ColumnPredecessorMinimum g rs0 dd m k y x best ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((vertical + (y * sizeof(INT)))) # Int  |-> (Znth y vv 0))
  **  (IntArray.missing_i vertical y 0 m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
.

Definition submatrix_columns_partial_solve_wit_18 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (y: Z) (x: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (x >= y)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (2 <= k)) (PreH14 : (k <= c)) (PreH15 : (0 <= y)) (PreH16 : (y < m)) (PreH17 : (0 <= x)) (PreH18 : (x <= y)) (PreH19 : (0 <= best)) (PreH20 : (best <= 1000000)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000)))) (PreH22 : forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000)))) (PreH23 : (ColumnTable g rs0 dd m k y )) (PreH24 : (ColumnPredecessorMinimum g rs0 dd m k y x best )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (x >= y) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= c) ”
  &&  “ (0 <= y) ”
  &&  “ (y < m) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 1000000) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> ((((Znth p vv 0) = (VerticalScore (g) (rs0) (r) (p))) /\ (0 <= (Znth p vv 0))) /\ ((Znth p vv 0) <= 16000))) ”
  &&  “ forall (p : Z), forall (q : Z), ((((0 <= p) /\ (p < q)) /\ (q < m)) -> ((((Znth q (Znth p hh inhabitant) 0) = (HorizontalScore (g) (rs0) (r) (p) (q))) /\ (0 <= (Znth q (Znth p hh inhabitant) 0))) /\ ((Znth q (Znth p hh inhabitant) 0) <= 16000))) ”
  &&  “ (ColumnTable g rs0 dd m k y ) ”
  &&  “ (ColumnPredecessorMinimum g rs0 dd m k y x best ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((dp + (((k * m ) + y ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dp ((k * m ) + y ) 0 272 dd )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
.

Definition submatrix_columns_partial_solve_wit_19 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (x < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs0 )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH13 : (k = (c + 1 ))) (PreH14 : (0 <= x)) (PreH15 : (x <= m)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000)) (PreH18 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH19 : (ColumnAnswerMinimum dd m c x answer )) (PreH20 : (((@Zlength (@list Z)) (g)) = n)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH22 : (((@Zlength (@list Z)) (hh)) = m)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (x < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (k = (c + 1 )) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (ColumnTable g rs0 dd m (c + 1 ) 0 ) ”
  &&  “ (ColumnAnswerMinimum dd m c x answer ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((dp + (((c * m ) + x ) * sizeof(INT)))) # Int  |-> (Znth ((c * m ) + x ) dd 0))
  **  (IntArray.missing_i dp ((c * m ) + x ) 0 272 dd )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
.

Definition submatrix_columns_partial_solve_wit_20 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (x: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((c * m ) + x ) dd 0) < answer)) (PreH2 : (x < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs0 )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n)))) (PreH14 : (k = (c + 1 ))) (PreH15 : (0 <= x)) (PreH16 : (x <= m)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (ColumnTable g rs0 dd m (c + 1 ) 0 )) (PreH20 : (ColumnAnswerMinimum dd m c x answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full dp 272 dd )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
|--
  “ ((Znth ((c * m ) + x ) dd 0) < answer) ”
  &&  “ (x < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs0 0)) /\ ((Znth p rs0 0) < n))) ”
  &&  “ (k = (c + 1 )) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (ColumnTable g rs0 dd m (c + 1 ) 0 ) ”
  &&  “ (ColumnAnswerMinimum dd m c x answer ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((dp + (((c * m ) + x ) * sizeof(INT)))) # Int  |-> (Znth ((c * m ) + x ) dd 0))
  **  (IntArray.missing_i dp ((c * m ) + x ) 0 272 dd )
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
.

(*----- Function submatrix -----*)

Definition submatrix_safety_wit_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (vv0: (@list Z)) (hh0: (@list (@list Z))) (dd0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (((@Zlength (@list Z)) (g)) = n)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (hh0)) = m)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16))),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv0 )
  **  (IntArray2.full horizontal m 16 hh0 )
  **  (IntArray.full dp 272 dd0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_safety_wit_2 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (0 <= k)) (PreH12 : (k <= r)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p))) (PreH14 : (((@Zlength (@list Z)) (g)) = n)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (hh)) = m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r ((@replace_Znth Z) (k) (k) (rs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition submatrix_safety_wit_3 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (0 <= k)) (PreH12 : (k <= r)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p))) (PreH14 : (((@Zlength (@list Z)) (g)) = n)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (hh)) = m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r ((@replace_Znth Z) (k) (k) (rs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_safety_wit_4 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (0 <= k)) (PreH12 : (k <= r)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p))) (PreH14 : (((@Zlength (@list Z)) (g)) = n)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (hh)) = m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000) ”
.

Definition submatrix_safety_wit_5 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (0 <= k)) (PreH12 : (k <= r)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p))) (PreH14 : (((@Zlength (@list Z)) (g)) = n)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (hh)) = m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "more" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 1000000)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_safety_wit_6 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (answer: Z) (more: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH12 : (k = r)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= 1000000)) (PreH15 : (more = 1)) (PreH16 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH17 : (((@Zlength (@list Z)) (g)) = n)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH19 : (((@Zlength (@list Z)) (hh)) = m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_safety_wit_7 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (answer: Z) (more: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH12 : (k = r)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= 1000000)) (PreH15 : (more = 0)) (PreH16 : (SubmatrixSpec g n m r c answer )) (PreH17 : (((@Zlength (@list Z)) (g)) = n)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH19 : (((@Zlength (@list Z)) (hh)) = m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_safety_wit_8 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (answer: Z) (more: Z)  `(Inhabited (@list Z)) (PreH1 : (more = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= 1000000)) (PreH16 : (more = 1)) (PreH17 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ False ”
.

Definition submatrix_safety_wit_9 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (answer: Z) (more: Z)  `(Inhabited (@list Z)) (PreH1 : (more <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= 1000000)) (PreH16 : (more = 0)) (PreH17 : (SubmatrixSpec g n m r c answer )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ False ”
.

Definition submatrix_safety_wit_10 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval < answer)) (PreH2 : (ColumnsMinimum g rs m c retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 480000)) (PreH5 : (((@Zlength (@list Z)) (g)) = n)) (PreH6 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH7 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH9 : (more <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 16)) (PreH12 : (1 <= m)) (PreH13 : (m <= 16)) (PreH14 : (1 <= r)) (PreH15 : (r <= n)) (PreH16 : (1 <= c)) (PreH17 : (c <= m)) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH19 : (mono_inc rs )) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH21 : (k = r)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 1000000)) (PreH24 : (more = 1)) (PreH25 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "pivot" ) )) # Int  |->_)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> retval)
  **  ((( &( "more" ) )) # Int  |-> more)
|--
  “ ((r - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r - 1 )) ”
.

Definition submatrix_safety_wit_11 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval < answer)) (PreH2 : (ColumnsMinimum g rs m c retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 480000)) (PreH5 : (((@Zlength (@list Z)) (g)) = n)) (PreH6 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH7 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH9 : (more <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 16)) (PreH12 : (1 <= m)) (PreH13 : (m <= 16)) (PreH14 : (1 <= r)) (PreH15 : (r <= n)) (PreH16 : (1 <= c)) (PreH17 : (c <= m)) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH19 : (mono_inc rs )) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH21 : (k = r)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 1000000)) (PreH24 : (more = 1)) (PreH25 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "pivot" ) )) # Int  |->_)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> retval)
  **  ((( &( "more" ) )) # Int  |-> more)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_safety_wit_12 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval >= answer)) (PreH2 : (ColumnsMinimum g rs m c retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 480000)) (PreH5 : (((@Zlength (@list Z)) (g)) = n)) (PreH6 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH7 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH9 : (more <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 16)) (PreH12 : (1 <= m)) (PreH13 : (m <= 16)) (PreH14 : (1 <= r)) (PreH15 : (r <= n)) (PreH16 : (1 <= c)) (PreH17 : (c <= m)) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH19 : (mono_inc rs )) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH21 : (k = r)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 1000000)) (PreH24 : (more = 1)) (PreH25 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "pivot" ) )) # Int  |->_)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "more" ) )) # Int  |-> more)
|--
  “ ((r - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r - 1 )) ”
.

Definition submatrix_safety_wit_13 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval >= answer)) (PreH2 : (ColumnsMinimum g rs m c retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 480000)) (PreH5 : (((@Zlength (@list Z)) (g)) = n)) (PreH6 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH7 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH9 : (more <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 16)) (PreH12 : (1 <= m)) (PreH13 : (m <= 16)) (PreH14 : (1 <= r)) (PreH15 : (r <= n)) (PreH16 : (1 <= c)) (PreH17 : (c <= m)) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH19 : (mono_inc rs )) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH21 : (k = r)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 1000000)) (PreH24 : (more = 1)) (PreH25 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "pivot" ) )) # Int  |->_)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "more" ) )) # Int  |-> more)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_safety_wit_14 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (mono_inc rs )) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH12 : (k = r)) (PreH13 : ((-1) <= pivot)) (PreH14 : (pivot < r)) (PreH15 : (more = 1)) (PreH16 : (0 <= value)) (PreH17 : (value <= 480000)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000)) (PreH20 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH21 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH22 : (((@Zlength (@list Z)) (g)) = n)) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH24 : (((@Zlength (@list Z)) (hh)) = m)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_safety_wit_15 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : ((-1) <= pivot)) (PreH15 : (pivot < r)) (PreH16 : (more = 1)) (PreH17 : (0 <= value)) (PreH18 : (value <= 480000)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000)) (PreH21 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH22 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((n - r ) + pivot ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - r ) + pivot )) ”
.

Definition submatrix_safety_wit_16 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : ((-1) <= pivot)) (PreH15 : (pivot < r)) (PreH16 : (more = 1)) (PreH17 : (0 <= value)) (PreH18 : (value <= 480000)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000)) (PreH21 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH22 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((n - r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - r )) ”
.

Definition submatrix_safety_wit_17 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth pivot rs 0) = ((n - r ) + pivot ))) (PreH2 : (pivot >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH14 : (k = r)) (PreH15 : ((-1) <= pivot)) (PreH16 : (pivot < r)) (PreH17 : (more = 1)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH23 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((pivot - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot - 1 )) ”
.

Definition submatrix_safety_wit_18 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth pivot rs 0) = ((n - r ) + pivot ))) (PreH2 : (pivot >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH14 : (k = r)) (PreH15 : ((-1) <= pivot)) (PreH16 : (pivot < r)) (PreH17 : (more = 1)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH23 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_safety_wit_19 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : ((-1) <= pivot)) (PreH15 : (pivot < r)) (PreH16 : (more = 1)) (PreH17 : (0 <= value)) (PreH18 : (value <= 480000)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000)) (PreH21 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH22 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_safety_wit_20 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH2 : (pivot >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH14 : (k = r)) (PreH15 : ((-1) <= pivot)) (PreH16 : (pivot < r)) (PreH17 : (more = 1)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH23 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_safety_wit_21 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : (pivot < 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH14 : (k = r)) (PreH15 : ((-1) <= pivot)) (PreH16 : (pivot < r)) (PreH17 : (more = 1)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH23 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ False ”
.

Definition submatrix_safety_wit_22 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot < 0)) (PreH2 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH3 : (pivot >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH15 : (k = r)) (PreH16 : ((-1) <= pivot)) (PreH17 : (pivot < r)) (PreH18 : (more = 1)) (PreH19 : (0 <= value)) (PreH20 : (value <= 480000)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH24 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ False ”
.

Definition submatrix_safety_wit_23 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot < 0)) (PreH2 : (pivot < 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH14 : (k = r)) (PreH15 : ((-1) <= pivot)) (PreH16 : (pivot < r)) (PreH17 : (more = 1)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH23 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition submatrix_safety_wit_24 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH3 : (pivot >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH15 : (k = r)) (PreH16 : ((-1) <= pivot)) (PreH17 : (pivot < r)) (PreH18 : (more = 1)) (PreH19 : (0 <= value)) (PreH20 : (value <= 480000)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH24 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((Znth pivot rs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth pivot rs 0) + 1 )) ”
.

Definition submatrix_safety_wit_25 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH3 : (pivot >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH15 : (k = r)) (PreH16 : ((-1) <= pivot)) (PreH17 : (pivot < r)) (PreH18 : (more = 1)) (PreH19 : (0 <= value)) (PreH20 : (value <= 480000)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH24 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_safety_wit_26 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH3 : (pivot >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH15 : (k = r)) (PreH16 : ((-1) <= pivot)) (PreH17 : (pivot < r)) (PreH18 : (more = 1)) (PreH19 : (0 <= value)) (PreH20 : (value <= 480000)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH24 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "next_row" ) )) # Int  |->_)
  **  (IntArray.full rows r ((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition submatrix_safety_wit_27 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH3 : (pivot >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH15 : (k = r)) (PreH16 : ((-1) <= pivot)) (PreH17 : (pivot < r)) (PreH18 : (more = 1)) (PreH19 : (0 <= value)) (PreH20 : (value <= 480000)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH24 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "next_row" ) )) # Int  |->_)
  **  (IntArray.full rows r ((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_safety_wit_28 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "next_row" ) )) # Int  |-> next_row)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (((Znth (next_row - 1 ) rs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (next_row - 1 ) rs 0) + 1 )) ”
.

Definition submatrix_safety_wit_29 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "next_row" ) )) # Int  |-> next_row)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((next_row - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next_row - 1 )) ”
.

Definition submatrix_safety_wit_30 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "next_row" ) )) # Int  |-> next_row)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_safety_wit_31 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "next_row" ) )) # Int  |-> next_row)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_safety_wit_32 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r ((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "next_row" ) )) # Int  |-> next_row)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ ((next_row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next_row + 1 )) ”
.

Definition submatrix_safety_wit_33 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r ((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "next_row" ) )) # Int  |-> next_row)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition submatrix_entail_wit_1 :=
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (vv0: (@list Z)) (hh0: (@list (@list Z))) (dd0: (@list Z)) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 16)) (PreH3 : (1 <= m)) (PreH4 : (m <= 16)) (PreH5 : (1 <= r)) (PreH6 : (r <= n)) (PreH7 : (1 <= c)) (PreH8 : (c <= m)) (PreH9 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH10 : (((@Zlength (@list Z)) (g)) = n)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH12 : (((@Zlength (@list Z)) (hh0)) = m)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16))),
  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs0 )
  **  (IntArray.full vertical m vv0 )
  **  (IntArray2.full horizontal m 16 hh0 )
  **  (IntArray.full dp 272 dd0 )
|--
  EX (rs: (@list Z))  (vv: (@list Z))  (hh: (@list (@list Z)))  (dd: (@list Z))  (k: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= r) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
) \/
(
forall (g: (@list (@list Z))) (rs0: (@list Z)) (vv0: (@list Z)) (hh0: (@list (@list Z))) (dd0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd0)) = 272)) (PreH2 : (((@Zlength Z) (vv0)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (((@Zlength (@list Z)) (g)) = n)) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH15 : (((@Zlength (@list Z)) (hh0)) = m)) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < 0)) -> ((Znth p rs0 0) = p)) ”
  &&  emp
).

Definition submatrix_entail_wit_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rs0: (@list Z)) (vv0: (@list Z)) (hh0: (@list (@list Z))) (dd0: (@list Z)) (n: Z) (m: Z) (r: Z) (c: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd0)) = 272)) (PreH2 : (((@Zlength Z) (vv0)) = m)) (PreH3 : (((@Zlength Z) (rs0)) = r)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (((@Zlength (@list Z)) (g)) = n)) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH15 : (((@Zlength (@list Z)) (hh0)) = m)) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh0 inhabitant))) = 16))),
  forall (p : Z), (((0 <= p) /\ (p < 0)) -> ((Znth p rs0 0) = p))
.

Definition submatrix_entail_wit_2 :=
(
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (0 <= k)) (PreH12 : (k <= r)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p))) (PreH14 : (((@Zlength (@list Z)) (g)) = n)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (hh)) = m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r ((@replace_Znth Z) (k) (k) (rs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (0 <= k_2) ”
  &&  “ (k_2 <= r) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < k_2)) -> ((Znth p rs_2 0) = p)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (k) (k) (rs)))) = r)) (PreH4 : (k < r)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (0 <= k)) (PreH15 : (k <= r)) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p))) (PreH17 : (((@Zlength (@list Z)) (g)) = n)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH19 : (((@Zlength (@list Z)) (hh)) = m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (k + 1 ))) -> ((Znth p ((@replace_Znth Z) (k) (k) (rs)) 0) = p)) ”
  &&  emp
).

Definition submatrix_entail_wit_2_split_goal_1 :=
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (k) (k) (rs)))) = r)) (PreH4 : (k < r)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (0 <= k)) (PreH15 : (k <= r)) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p))) (PreH17 : (((@Zlength (@list Z)) (g)) = n)) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH19 : (((@Zlength (@list Z)) (hh)) = m)) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), (((0 <= p) /\ (p < (k + 1 ))) -> ((Znth p ((@replace_Znth Z) (k) (k) (rs)) 0) = p))
.

Definition submatrix_entail_wit_3 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (0 <= k)) (PreH12 : (k <= r)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p))) (PreH14 : (((@Zlength (@list Z)) (g)) = n)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (hh)) = m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "more" ) )) # Int  |-> 1)
  **  ((( &( "answer" ) )) # Int  |-> 1000000)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  (EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (answer: Z)  (more: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_2 = r) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (more = 1) ”
  &&  “ (RowPrefixMinimum g rs_2 n m r c 0 answer ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 ))
  ||
  (EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_3: Z)  (answer_2: Z)  (more_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_3 = r) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (more_2 = 0) ”
  &&  “ (SubmatrixSpec g n m r c answer_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_3)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 ))
.

Definition submatrix_entail_wit_4_1 :=
(
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval < answer)) (PreH2 : (ColumnsMinimum g rs m c retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 480000)) (PreH5 : (((@Zlength (@list Z)) (g)) = n)) (PreH6 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH7 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH9 : (more <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 16)) (PreH12 : (1 <= m)) (PreH13 : (m <= 16)) (PreH14 : (1 <= r)) (PreH15 : (r <= n)) (PreH16 : (1 <= c)) (PreH17 : (c <= m)) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH19 : (mono_inc rs )) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH21 : (k = r)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 1000000)) (PreH24 : (more = 1)) (PreH25 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "pivot" ) )) # Int  |-> (r - 1 ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> retval)
  **  ((( &( "more" ) )) # Int  |-> more)
|--
  EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_3: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (pivot: Z)  (more_2: Z)  (value: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_2 = r) ”
  &&  “ ((-1) <= pivot) ”
  &&  “ (pivot < r) ”
  &&  “ (more_2 = 1) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 480000) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (RowPrefixMinimum g rs_2 n m r c 1 answer_2 ) ”
  &&  “ forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs_2 0) = ((n - r ) + p ))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_3)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_3 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_3 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : (retval < answer)) (PreH5 : (ColumnsMinimum g rs m c retval )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 480000)) (PreH8 : (((@Zlength (@list Z)) (g)) = n)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH10 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH12 : (more <> 0)) (PreH13 : (1 <= n)) (PreH14 : (n <= 16)) (PreH15 : (1 <= m)) (PreH16 : (m <= 16)) (PreH17 : (1 <= r)) (PreH18 : (r <= n)) (PreH19 : (1 <= c)) (PreH20 : (c <= m)) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH22 : (mono_inc rs )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH24 : (k = r)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 1000000)) (PreH27 : (more = 1)) (PreH28 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), ((((r - 1 ) < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p ))) ”
  &&  “ (RowPrefixMinimum g rs n m r c 1 retval ) ”
  &&  emp
).

Definition submatrix_entail_wit_4_1_split_goal_1 :=
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : (retval < answer)) (PreH5 : (ColumnsMinimum g rs m c retval )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 480000)) (PreH8 : (((@Zlength (@list Z)) (g)) = n)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH10 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH12 : (more <> 0)) (PreH13 : (1 <= n)) (PreH14 : (n <= 16)) (PreH15 : (1 <= m)) (PreH16 : (m <= 16)) (PreH17 : (1 <= r)) (PreH18 : (r <= n)) (PreH19 : (1 <= c)) (PreH20 : (c <= m)) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH22 : (mono_inc rs )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH24 : (k = r)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 1000000)) (PreH27 : (more = 1)) (PreH28 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), ((((r - 1 ) < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))
.

Definition submatrix_entail_wit_4_1_split_goal_2 :=
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : (retval < answer)) (PreH5 : (ColumnsMinimum g rs m c retval )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 480000)) (PreH8 : (((@Zlength (@list Z)) (g)) = n)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH10 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH12 : (more <> 0)) (PreH13 : (1 <= n)) (PreH14 : (n <= 16)) (PreH15 : (1 <= m)) (PreH16 : (m <= 16)) (PreH17 : (1 <= r)) (PreH18 : (r <= n)) (PreH19 : (1 <= c)) (PreH20 : (c <= m)) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH22 : (mono_inc rs )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH24 : (k = r)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 1000000)) (PreH27 : (more = 1)) (PreH28 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (RowPrefixMinimum g rs n m r c 1 retval )
.

Definition submatrix_entail_wit_4_2 :=
(
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (retval >= answer)) (PreH2 : (ColumnsMinimum g rs m c retval )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 480000)) (PreH5 : (((@Zlength (@list Z)) (g)) = n)) (PreH6 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH7 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH8 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH9 : (more <> 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 16)) (PreH12 : (1 <= m)) (PreH13 : (m <= 16)) (PreH14 : (1 <= r)) (PreH15 : (r <= n)) (PreH16 : (1 <= c)) (PreH17 : (c <= m)) (PreH18 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH19 : (mono_inc rs )) (PreH20 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH21 : (k = r)) (PreH22 : (0 <= answer)) (PreH23 : (answer <= 1000000)) (PreH24 : (more = 1)) (PreH25 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH26 : (((@Zlength (@list Z)) (g)) = n)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH28 : (((@Zlength (@list Z)) (hh)) = m)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "pivot" ) )) # Int  |-> (r - 1 ))
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd )
  **  ((( &( "value" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "more" ) )) # Int  |-> more)
|--
  EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_3: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (pivot: Z)  (more_2: Z)  (value: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_2 = r) ”
  &&  “ ((-1) <= pivot) ”
  &&  “ (pivot < r) ”
  &&  “ (more_2 = 1) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 480000) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (RowPrefixMinimum g rs_2 n m r c 1 answer_2 ) ”
  &&  “ forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs_2 0) = ((n - r ) + p ))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_3)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_3 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_3 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : (retval >= answer)) (PreH5 : (ColumnsMinimum g rs m c retval )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 480000)) (PreH8 : (((@Zlength (@list Z)) (g)) = n)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH10 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH12 : (more <> 0)) (PreH13 : (1 <= n)) (PreH14 : (n <= 16)) (PreH15 : (1 <= m)) (PreH16 : (m <= 16)) (PreH17 : (1 <= r)) (PreH18 : (r <= n)) (PreH19 : (1 <= c)) (PreH20 : (c <= m)) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH22 : (mono_inc rs )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH24 : (k = r)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 1000000)) (PreH27 : (more = 1)) (PreH28 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), ((((r - 1 ) < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p ))) ”
  &&  “ (RowPrefixMinimum g rs n m r c 1 answer ) ”
  &&  emp
).

Definition submatrix_entail_wit_4_2_split_goal_1 :=
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : (retval >= answer)) (PreH5 : (ColumnsMinimum g rs m c retval )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 480000)) (PreH8 : (((@Zlength (@list Z)) (g)) = n)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH10 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH12 : (more <> 0)) (PreH13 : (1 <= n)) (PreH14 : (n <= 16)) (PreH15 : (1 <= m)) (PreH16 : (m <= 16)) (PreH17 : (1 <= r)) (PreH18 : (r <= n)) (PreH19 : (1 <= c)) (PreH20 : (c <= m)) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH22 : (mono_inc rs )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH24 : (k = r)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 1000000)) (PreH27 : (more = 1)) (PreH28 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), ((((r - 1 ) < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))
.

Definition submatrix_entail_wit_4_2_split_goal_2 :=
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (hh: (@list (@list Z))) (k: Z) (answer: Z) (more: Z) (retval: Z) (vv: (@list Z)) (hh_2: (@list (@list Z))) (dd: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : (retval >= answer)) (PreH5 : (ColumnsMinimum g rs m c retval )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 480000)) (PreH8 : (((@Zlength (@list Z)) (g)) = n)) (PreH9 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH10 : (((@Zlength (@list Z)) (hh_2)) = m)) (PreH11 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16))) (PreH12 : (more <> 0)) (PreH13 : (1 <= n)) (PreH14 : (n <= 16)) (PreH15 : (1 <= m)) (PreH16 : (m <= 16)) (PreH17 : (1 <= r)) (PreH18 : (r <= n)) (PreH19 : (1 <= c)) (PreH20 : (c <= m)) (PreH21 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH22 : (mono_inc rs )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH24 : (k = r)) (PreH25 : (0 <= answer)) (PreH26 : (answer <= 1000000)) (PreH27 : (more = 1)) (PreH28 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH29 : (((@Zlength (@list Z)) (g)) = n)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH31 : (((@Zlength (@list Z)) (hh)) = m)) (PreH32 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (RowPrefixMinimum g rs n m r c 1 answer )
.

Definition submatrix_entail_wit_5 :=
(
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth pivot rs 0) = ((n - r ) + pivot ))) (PreH2 : (pivot >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH14 : (k = r)) (PreH15 : ((-1) <= pivot)) (PreH16 : (pivot < r)) (PreH17 : (more = 1)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH23 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> (pivot - 1 ))
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (pivot_2: Z)  (more_2: Z)  (value_2: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_2 = r) ”
  &&  “ ((-1) <= pivot_2) ”
  &&  “ (pivot_2 < r) ”
  &&  “ (more_2 = 1) ”
  &&  “ (0 <= value_2) ”
  &&  “ (value_2 <= 480000) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (RowPrefixMinimum g rs_2 n m r c 1 answer_2 ) ”
  &&  “ forall (p : Z), (((pivot_2 < p) /\ (p < r)) -> ((Znth p rs_2 0) = ((n - r ) + p ))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : ((Znth pivot rs 0) = ((n - r ) + pivot ))) (PreH5 : (pivot >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH17 : (k = r)) (PreH18 : ((-1) <= pivot)) (PreH19 : (pivot < r)) (PreH20 : (more = 1)) (PreH21 : (0 <= value)) (PreH22 : (value <= 480000)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= 1000000)) (PreH25 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH26 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH27 : (((@Zlength (@list Z)) (g)) = n)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH29 : (((@Zlength (@list Z)) (hh)) = m)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ forall (p : Z), ((((pivot - 1 ) < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p ))) ”
  &&  emp
).

Definition submatrix_entail_wit_5_split_goal_1 :=
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : ((Znth pivot rs 0) = ((n - r ) + pivot ))) (PreH5 : (pivot >= 0)) (PreH6 : (1 <= n)) (PreH7 : (n <= 16)) (PreH8 : (1 <= m)) (PreH9 : (m <= 16)) (PreH10 : (1 <= r)) (PreH11 : (r <= n)) (PreH12 : (1 <= c)) (PreH13 : (c <= m)) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH15 : (mono_inc rs )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH17 : (k = r)) (PreH18 : ((-1) <= pivot)) (PreH19 : (pivot < r)) (PreH20 : (more = 1)) (PreH21 : (0 <= value)) (PreH22 : (value <= 480000)) (PreH23 : (0 <= answer)) (PreH24 : (answer <= 1000000)) (PreH25 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH26 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH27 : (((@Zlength (@list Z)) (g)) = n)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH29 : (((@Zlength (@list Z)) (hh)) = m)) (PreH30 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  forall (p : Z), ((((pivot - 1 ) < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))
.

Definition submatrix_entail_wit_6 :=
(
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH3 : (pivot >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH15 : (k = r)) (PreH16 : ((-1) <= pivot)) (PreH17 : (pivot < r)) (PreH18 : (more = 1)) (PreH19 : (0 <= value)) (PreH20 : (value <= 480000)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH24 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "next_row" ) )) # Int  |-> (pivot + 1 ))
  **  (IntArray.full rows r ((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (old: (@list Z))  (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (pivot_2: Z)  (next_row: Z)  (value_2: Z)  (more_2: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_2 = r) ”
  &&  “ (0 <= pivot_2) ”
  &&  “ (pivot_2 < r) ”
  &&  “ ((pivot_2 + 1 ) <= next_row) ”
  &&  “ (next_row <= r) ”
  &&  “ (0 <= value_2) ”
  &&  “ (value_2 <= 480000) ”
  &&  “ (more_2 = 1) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (RowPrefixMinimum g old n m r c 1 answer_2 ) ”
  &&  “ (RowSuccessorPrefix old rs_2 n r pivot_2 next_row ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "next_row" ) )) # Int  |-> next_row)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)))) = r)) (PreH4 : (pivot >= 0)) (PreH5 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH6 : (pivot >= 0)) (PreH7 : (1 <= n)) (PreH8 : (n <= 16)) (PreH9 : (1 <= m)) (PreH10 : (m <= 16)) (PreH11 : (1 <= r)) (PreH12 : (r <= n)) (PreH13 : (1 <= c)) (PreH14 : (c <= m)) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH16 : (mono_inc rs )) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH18 : (k = r)) (PreH19 : ((-1) <= pivot)) (PreH20 : (pivot < r)) (PreH21 : (more = 1)) (PreH22 : (0 <= value)) (PreH23 : (value <= 480000)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= 1000000)) (PreH26 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH27 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  EX (old: (@list Z)) ,
  “ (mono_inc ((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)))))) -> ((0 <= (Znth p ((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)) 0)) /\ ((Znth p ((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)) 0) < ((@Zlength (@list Z)) (g))))) ”
  &&  “ (0 <= pivot) ”
  &&  “ ((pivot + 1 ) <= (pivot + 1 )) ”
  &&  “ ((pivot + 1 ) <= ((@Zlength Z) (((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs))))) ”
  &&  “ (RowPrefixMinimum g old ((@Zlength (@list Z)) (g)) ((@Zlength Z) (vv)) ((@Zlength Z) (((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)))) c 1 answer ) ”
  &&  “ (RowSuccessorPrefix old ((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)) ((@Zlength (@list Z)) (g)) ((@Zlength Z) (((@replace_Znth Z) (pivot) (((Znth pivot rs 0) + 1 )) (rs)))) pivot (pivot + 1 ) ) ”
  &&  emp
).

Definition submatrix_entail_wit_7 :=
(
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r ((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "next_row" ) )) # Int  |-> (next_row + 1 ))
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (old_2: (@list Z))  (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (pivot_2: Z)  (next_row_2: Z)  (value_2: Z)  (more_2: Z)  (answer_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_2 = r) ”
  &&  “ (0 <= pivot_2) ”
  &&  “ (pivot_2 < r) ”
  &&  “ ((pivot_2 + 1 ) <= next_row_2) ”
  &&  “ (next_row_2 <= r) ”
  &&  “ (0 <= value_2) ”
  &&  “ (value_2 <= 480000) ”
  &&  “ (more_2 = 1) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (RowPrefixMinimum g old_2 n m r c 1 answer_2 ) ”
  &&  “ (RowSuccessorPrefix old_2 rs_2 n r pivot_2 next_row_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "pivot" ) )) # Int  |-> pivot_2)
  **  ((( &( "next_row" ) )) # Int  |-> next_row_2)
  **  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)))) = r)) (PreH4 : (next_row < r)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH16 : (k = r)) (PreH17 : (0 <= pivot)) (PreH18 : (pivot < r)) (PreH19 : ((pivot + 1 ) <= next_row)) (PreH20 : (next_row <= r)) (PreH21 : (0 <= value)) (PreH22 : (value <= 480000)) (PreH23 : (more = 1)) (PreH24 : (0 <= answer)) (PreH25 : (answer <= 1000000)) (PreH26 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH27 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH28 : (((@Zlength (@list Z)) (g)) = n)) (PreH29 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH30 : (((@Zlength (@list Z)) (hh)) = m)) (PreH31 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  EX (old_2: (@list Z)) ,
  “ (mono_inc ((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)))))) -> ((0 <= (Znth p ((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)) 0)) /\ ((Znth p ((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)) 0) < ((@Zlength (@list Z)) (g))))) ”
  &&  “ ((pivot + 1 ) <= (next_row + 1 )) ”
  &&  “ ((next_row + 1 ) <= ((@Zlength Z) (((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs))))) ”
  &&  “ (RowPrefixMinimum g old_2 ((@Zlength (@list Z)) (g)) ((@Zlength Z) (vv)) ((@Zlength Z) (((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)))) c 1 answer ) ”
  &&  “ (RowSuccessorPrefix old_2 ((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)) ((@Zlength (@list Z)) (g)) ((@Zlength Z) (((@replace_Znth Z) (next_row) (((Znth (next_row - 1 ) rs 0) + 1 )) (rs)))) pivot (next_row + 1 ) ) ”
  &&  emp
).

Definition submatrix_entail_wit_8_1 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot < 0)) (PreH2 : (pivot < 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 16)) (PreH5 : (1 <= m)) (PreH6 : (m <= 16)) (PreH7 : (1 <= r)) (PreH8 : (r <= n)) (PreH9 : (1 <= c)) (PreH10 : (c <= m)) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH12 : (mono_inc rs )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH14 : (k = r)) (PreH15 : ((-1) <= pivot)) (PreH16 : (pivot < r)) (PreH17 : (more = 1)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (0 <= answer)) (PreH21 : (answer <= 1000000)) (PreH22 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH23 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH24 : (((@Zlength (@list Z)) (g)) = n)) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH26 : (((@Zlength (@list Z)) (hh)) = m)) (PreH27 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "more" ) )) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  (EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (answer_2: Z)  (more_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_2 = r) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (more_2 = 1) ”
  &&  “ (RowPrefixMinimum g rs_2 n m r c 0 answer_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 ))
  ||
  (EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_3: Z)  (answer_3: Z)  (more_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_3 = r) ”
  &&  “ (0 <= answer_3) ”
  &&  “ (answer_3 <= 1000000) ”
  &&  “ (more_3 = 0) ”
  &&  “ (SubmatrixSpec g n m r c answer_3 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_3)
  **  ((( &( "answer" ) )) # Int  |-> answer_3)
  **  ((( &( "more" ) )) # Int  |-> more_3)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 ))
.

Definition submatrix_entail_wit_8_2 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row >= r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  (EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_2: Z)  (answer_2: Z)  (more_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_2 = r) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000) ”
  &&  “ (more_2 = 1) ”
  &&  “ (RowPrefixMinimum g rs_2 n m r c 0 answer_2 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 ))
  ||
  (EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z))  (k_3: Z)  (answer_3: Z)  (more_3: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs_2 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs_2 0)) /\ ((Znth p rs_2 0) < n))) ”
  &&  “ (k_3 = r) ”
  &&  “ (0 <= answer_3) ”
  &&  “ (answer_3 <= 1000000) ”
  &&  “ (more_3 = 0) ”
  &&  “ (SubmatrixSpec g n m r c answer_3 ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "rows" ) )) # Ptr  |-> rows)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "k" ) )) # Int  |-> k_3)
  **  ((( &( "answer" ) )) # Int  |-> answer_3)
  **  ((( &( "more" ) )) # Int  |-> more_3)
  **  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 ))
.

Definition submatrix_return_wit_1 :=
(
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (answer: Z) (more: Z)  `(Inhabited (@list Z)) (PreH1 : (more = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= 1000000)) (PreH16 : (more = 0)) (PreH17 : (SubmatrixSpec g n m r c answer )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  EX (rs_2: (@list Z))  (vv_2: (@list Z))  (hh_2: (@list (@list Z)))  (dd_2: (@list Z)) ,
  “ (SubmatrixSpec g n m r c answer ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 480000) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh_2)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh_2 inhabitant))) = 16)) ”
  &&  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs_2 )
  **  (IntArray.full vertical m vv_2 )
  **  (IntArray2.full horizontal m 16 hh_2 )
  **  (IntArray.full dp 272 dd_2 )
) \/
(
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (answer: Z) (more: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : (more = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH16 : (k = r)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (more = 0)) (PreH20 : (SubmatrixSpec g n m r c answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  TT && emp 
|--
  “ (answer <= 480000) ”
  &&  emp
).

Definition submatrix_return_wit_1_split_goal_1 :=
forall (g: (@list (@list Z))) (n: Z) (m: Z) (r: Z) (c: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (answer: Z) (more: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (dd)) = 272)) (PreH2 : (((@Zlength Z) (vv)) = m)) (PreH3 : (((@Zlength Z) (rs)) = r)) (PreH4 : (more = 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 16)) (PreH7 : (1 <= m)) (PreH8 : (m <= 16)) (PreH9 : (1 <= r)) (PreH10 : (r <= n)) (PreH11 : (1 <= c)) (PreH12 : (c <= m)) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH14 : (mono_inc rs )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH16 : (k = r)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000)) (PreH19 : (more = 0)) (PreH20 : (SubmatrixSpec g n m r c answer )) (PreH21 : (((@Zlength (@list Z)) (g)) = n)) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH23 : (((@Zlength (@list Z)) (hh)) = m)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (answer <= 480000)
.

Definition submatrix_partial_solve_wit_1 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (0 <= k)) (PreH12 : (k <= r)) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p))) (PreH14 : (((@Zlength (@list Z)) (g)) = n)) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH16 : (((@Zlength (@list Z)) (hh)) = m)) (PreH17 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (k < r) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= r) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < k)) -> ((Znth p rs 0) = p)) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + (k * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i rows k 0 r rs )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_partial_solve_wit_2 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (answer: Z) (more: Z)  `(Inhabited (@list Z)) (PreH1 : (more <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= answer)) (PreH15 : (answer <= 1000000)) (PreH16 : (more = 1)) (PreH17 : (RowPrefixMinimum g rs n m r c 0 answer )) (PreH18 : (((@Zlength (@list Z)) (g)) = n)) (PreH19 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH20 : (((@Zlength (@list Z)) (hh)) = m)) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  “ (more <> 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n))) ”
  &&  “ (k = r) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (more = 1) ”
  &&  “ (RowPrefixMinimum g rs n m r c 0 answer ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_partial_solve_wit_3 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : ((-1) <= pivot)) (PreH15 : (pivot < r)) (PreH16 : (more = 1)) (PreH17 : (0 <= value)) (PreH18 : (value <= 480000)) (PreH19 : (0 <= answer)) (PreH20 : (answer <= 1000000)) (PreH21 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH22 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH23 : (((@Zlength (@list Z)) (g)) = n)) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH25 : (((@Zlength (@list Z)) (hh)) = m)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (pivot >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n))) ”
  &&  “ (k = r) ”
  &&  “ ((-1) <= pivot) ”
  &&  “ (pivot < r) ”
  &&  “ (more = 1) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 480000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (RowPrefixMinimum g rs n m r c 1 answer ) ”
  &&  “ forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p ))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + (pivot * sizeof(INT)))) # Int  |-> (Znth pivot rs 0))
  **  (IntArray.missing_i rows pivot 0 r rs )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_partial_solve_wit_4 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH3 : (pivot >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH15 : (k = r)) (PreH16 : ((-1) <= pivot)) (PreH17 : (pivot < r)) (PreH18 : (more = 1)) (PreH19 : (0 <= value)) (PreH20 : (value <= 480000)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH24 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (pivot >= 0) ”
  &&  “ ((Znth pivot rs 0) <> ((n - r ) + pivot )) ”
  &&  “ (pivot >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n))) ”
  &&  “ (k = r) ”
  &&  “ ((-1) <= pivot) ”
  &&  “ (pivot < r) ”
  &&  “ (more = 1) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 480000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (RowPrefixMinimum g rs n m r c 1 answer ) ”
  &&  “ forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p ))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + (pivot * sizeof(INT)))) # Int  |-> (Znth pivot rs 0))
  **  (IntArray.missing_i rows pivot 0 r rs )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_partial_solve_wit_5 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (more: Z) (value: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (pivot >= 0)) (PreH2 : ((Znth pivot rs 0) <> ((n - r ) + pivot ))) (PreH3 : (pivot >= 0)) (PreH4 : (1 <= n)) (PreH5 : (n <= 16)) (PreH6 : (1 <= m)) (PreH7 : (m <= 16)) (PreH8 : (1 <= r)) (PreH9 : (r <= n)) (PreH10 : (1 <= c)) (PreH11 : (c <= m)) (PreH12 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH13 : (mono_inc rs )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH15 : (k = r)) (PreH16 : ((-1) <= pivot)) (PreH17 : (pivot < r)) (PreH18 : (more = 1)) (PreH19 : (0 <= value)) (PreH20 : (value <= 480000)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g rs n m r c 1 answer )) (PreH24 : forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p )))) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (pivot >= 0) ”
  &&  “ ((Znth pivot rs 0) <> ((n - r ) + pivot )) ”
  &&  “ (pivot >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n))) ”
  &&  “ (k = r) ”
  &&  “ ((-1) <= pivot) ”
  &&  “ (pivot < r) ”
  &&  “ (more = 1) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 480000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (RowPrefixMinimum g rs n m r c 1 answer ) ”
  &&  “ forall (p : Z), (((pivot < p) /\ (p < r)) -> ((Znth p rs 0) = ((n - r ) + p ))) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + (pivot * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i rows pivot 0 r rs )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_partial_solve_wit_6 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray2.full a n m g )
  **  (IntArray.full rows r rs )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (next_row < r) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n))) ”
  &&  “ (k = r) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < r) ”
  &&  “ ((pivot + 1 ) <= next_row) ”
  &&  “ (next_row <= r) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 480000) ”
  &&  “ (more = 1) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (RowPrefixMinimum g old n m r c 1 answer ) ”
  &&  “ (RowSuccessorPrefix old rs n r pivot next_row ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + ((next_row - 1 ) * sizeof(INT)))) # Int  |-> (Znth (next_row - 1 ) rs 0))
  **  (IntArray.missing_i rows (next_row - 1 ) 0 r rs )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Definition submatrix_partial_solve_wit_7 :=
forall (g: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (r: Z) (c: Z) (rows: Z) (vertical: Z) (horizontal: Z) (dp: Z) (old: (@list Z)) (rs: (@list Z)) (vv: (@list Z)) (hh: (@list (@list Z))) (dd: (@list Z)) (k: Z) (pivot: Z) (next_row: Z) (value: Z) (more: Z) (answer: Z)  `(Inhabited (@list Z)) (PreH1 : (next_row < r)) (PreH2 : (1 <= n)) (PreH3 : (n <= 16)) (PreH4 : (1 <= m)) (PreH5 : (m <= 16)) (PreH6 : (1 <= r)) (PreH7 : (r <= n)) (PreH8 : (1 <= c)) (PreH9 : (c <= m)) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000)))) (PreH11 : (mono_inc rs )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n)))) (PreH13 : (k = r)) (PreH14 : (0 <= pivot)) (PreH15 : (pivot < r)) (PreH16 : ((pivot + 1 ) <= next_row)) (PreH17 : (next_row <= r)) (PreH18 : (0 <= value)) (PreH19 : (value <= 480000)) (PreH20 : (more = 1)) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 1000000)) (PreH23 : (RowPrefixMinimum g old n m r c 1 answer )) (PreH24 : (RowSuccessorPrefix old rs n r pivot next_row )) (PreH25 : (((@Zlength (@list Z)) (g)) = n)) (PreH26 : forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m))) (PreH27 : (((@Zlength (@list Z)) (hh)) = m)) (PreH28 : forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16))),
  (IntArray.full rows r rs )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
|--
  “ (next_row < r) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 16) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 16) ”
  &&  “ (1 <= r) ”
  &&  “ (r <= n) ”
  &&  “ (1 <= c) ”
  &&  “ (c <= m) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < n)) /\ (0 <= q)) /\ (q < m)) -> ((1 <= (Znth q (Znth p g inhabitant) 0)) /\ ((Znth q (Znth p g inhabitant) 0) <= 1000))) ”
  &&  “ (mono_inc rs ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < r)) -> ((0 <= (Znth p rs 0)) /\ ((Znth p rs 0) < n))) ”
  &&  “ (k = r) ”
  &&  “ (0 <= pivot) ”
  &&  “ (pivot < r) ”
  &&  “ ((pivot + 1 ) <= next_row) ”
  &&  “ (next_row <= r) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 480000) ”
  &&  “ (more = 1) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000) ”
  &&  “ (RowPrefixMinimum g old n m r c 1 answer ) ”
  &&  “ (RowSuccessorPrefix old rs n r pivot next_row ) ”
  &&  “ (((@Zlength (@list Z)) (g)) = n) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < n)) -> (((@Zlength Z) ((Znth p g inhabitant))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (hh)) = m) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < m)) -> (((@Zlength Z) ((Znth p hh inhabitant))) = 16)) ”
  &&  (((rows + (next_row * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i rows next_row 0 r rs )
  **  (IntArray2.full a n m g )
  **  (IntArray.full vertical m vv )
  **  (IntArray2.full horizontal m 16 hh )
  **  (IntArray.full dp 272 dd )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.
Axiom proof_of_submatrix_columns_safety_wit_1 : submatrix_columns_safety_wit_1.
Axiom proof_of_submatrix_columns_safety_wit_2 : submatrix_columns_safety_wit_2.
Axiom proof_of_submatrix_columns_safety_wit_3 : submatrix_columns_safety_wit_3.
Axiom proof_of_submatrix_columns_safety_wit_4 : submatrix_columns_safety_wit_4.
Axiom proof_of_submatrix_columns_safety_wit_5 : submatrix_columns_safety_wit_5.
Axiom proof_of_submatrix_columns_safety_wit_6 : submatrix_columns_safety_wit_6.
Axiom proof_of_submatrix_columns_safety_wit_7 : submatrix_columns_safety_wit_7.
Axiom proof_of_submatrix_columns_safety_wit_8 : submatrix_columns_safety_wit_8.
Axiom proof_of_submatrix_columns_safety_wit_9 : submatrix_columns_safety_wit_9.
Axiom proof_of_submatrix_columns_safety_wit_10 : submatrix_columns_safety_wit_10.
Axiom proof_of_submatrix_columns_safety_wit_11 : submatrix_columns_safety_wit_11.
Axiom proof_of_submatrix_columns_safety_wit_12 : submatrix_columns_safety_wit_12.
Axiom proof_of_submatrix_columns_safety_wit_13 : submatrix_columns_safety_wit_13.
Axiom proof_of_submatrix_columns_safety_wit_14 : submatrix_columns_safety_wit_14.
Axiom proof_of_submatrix_columns_safety_wit_15 : submatrix_columns_safety_wit_15.
Axiom proof_of_submatrix_columns_safety_wit_16 : submatrix_columns_safety_wit_16.
Axiom proof_of_submatrix_columns_safety_wit_17 : submatrix_columns_safety_wit_17.
Axiom proof_of_submatrix_columns_safety_wit_18 : submatrix_columns_safety_wit_18.
Axiom proof_of_submatrix_columns_safety_wit_19 : submatrix_columns_safety_wit_19.
Axiom proof_of_submatrix_columns_safety_wit_20 : submatrix_columns_safety_wit_20.
Axiom proof_of_submatrix_columns_safety_wit_21 : submatrix_columns_safety_wit_21.
Axiom proof_of_submatrix_columns_safety_wit_22 : submatrix_columns_safety_wit_22.
Axiom proof_of_submatrix_columns_safety_wit_23 : submatrix_columns_safety_wit_23.
Axiom proof_of_submatrix_columns_safety_wit_24 : submatrix_columns_safety_wit_24.
Axiom proof_of_submatrix_columns_safety_wit_25 : submatrix_columns_safety_wit_25.
Axiom proof_of_submatrix_columns_safety_wit_26 : submatrix_columns_safety_wit_26.
Axiom proof_of_submatrix_columns_safety_wit_27 : submatrix_columns_safety_wit_27.
Axiom proof_of_submatrix_columns_safety_wit_28 : submatrix_columns_safety_wit_28.
Axiom proof_of_submatrix_columns_safety_wit_29 : submatrix_columns_safety_wit_29.
Axiom proof_of_submatrix_columns_safety_wit_30 : submatrix_columns_safety_wit_30.
Axiom proof_of_submatrix_columns_safety_wit_31 : submatrix_columns_safety_wit_31.
Axiom proof_of_submatrix_columns_safety_wit_32 : submatrix_columns_safety_wit_32.
Axiom proof_of_submatrix_columns_safety_wit_33 : submatrix_columns_safety_wit_33.
Axiom proof_of_submatrix_columns_safety_wit_34 : submatrix_columns_safety_wit_34.
Axiom proof_of_submatrix_columns_safety_wit_35 : submatrix_columns_safety_wit_35.
Axiom proof_of_submatrix_columns_safety_wit_36 : submatrix_columns_safety_wit_36.
Axiom proof_of_submatrix_columns_safety_wit_37 : submatrix_columns_safety_wit_37.
Axiom proof_of_submatrix_columns_safety_wit_38 : submatrix_columns_safety_wit_38.
Axiom proof_of_submatrix_columns_safety_wit_39 : submatrix_columns_safety_wit_39.
Axiom proof_of_submatrix_columns_safety_wit_40 : submatrix_columns_safety_wit_40.
Axiom proof_of_submatrix_columns_safety_wit_41 : submatrix_columns_safety_wit_41.
Axiom proof_of_submatrix_columns_safety_wit_42 : submatrix_columns_safety_wit_42.
Axiom proof_of_submatrix_columns_safety_wit_43 : submatrix_columns_safety_wit_43.
Axiom proof_of_submatrix_columns_safety_wit_44 : submatrix_columns_safety_wit_44.
Axiom proof_of_submatrix_columns_safety_wit_45 : submatrix_columns_safety_wit_45.
Axiom proof_of_submatrix_columns_safety_wit_46 : submatrix_columns_safety_wit_46.
Axiom proof_of_submatrix_columns_safety_wit_47 : submatrix_columns_safety_wit_47.
Axiom proof_of_submatrix_columns_safety_wit_48 : submatrix_columns_safety_wit_48.
Axiom proof_of_submatrix_columns_safety_wit_49 : submatrix_columns_safety_wit_49.
Axiom proof_of_submatrix_columns_safety_wit_50 : submatrix_columns_safety_wit_50.
Axiom proof_of_submatrix_columns_safety_wit_51 : submatrix_columns_safety_wit_51.
Axiom proof_of_submatrix_columns_safety_wit_52 : submatrix_columns_safety_wit_52.
Axiom proof_of_submatrix_columns_safety_wit_53 : submatrix_columns_safety_wit_53.
Axiom proof_of_submatrix_columns_safety_wit_54 : submatrix_columns_safety_wit_54.
Axiom proof_of_submatrix_columns_safety_wit_55 : submatrix_columns_safety_wit_55.
Axiom proof_of_submatrix_columns_safety_wit_56 : submatrix_columns_safety_wit_56.
Axiom proof_of_submatrix_columns_safety_wit_57 : submatrix_columns_safety_wit_57.
Axiom proof_of_submatrix_columns_safety_wit_58 : submatrix_columns_safety_wit_58.
Axiom proof_of_submatrix_columns_safety_wit_59 : submatrix_columns_safety_wit_59.
Axiom proof_of_submatrix_columns_safety_wit_60 : submatrix_columns_safety_wit_60.
Axiom proof_of_submatrix_columns_safety_wit_61 : submatrix_columns_safety_wit_61.
Axiom proof_of_submatrix_columns_safety_wit_62 : submatrix_columns_safety_wit_62.
Axiom proof_of_submatrix_columns_safety_wit_63 : submatrix_columns_safety_wit_63.
Axiom proof_of_submatrix_columns_safety_wit_64 : submatrix_columns_safety_wit_64.
Axiom proof_of_submatrix_columns_safety_wit_65 : submatrix_columns_safety_wit_65.
Axiom proof_of_submatrix_columns_safety_wit_66 : submatrix_columns_safety_wit_66.
Axiom proof_of_submatrix_columns_entail_wit_1 : submatrix_columns_entail_wit_1.
Axiom proof_of_submatrix_columns_entail_wit_2 : submatrix_columns_entail_wit_2.
Axiom proof_of_submatrix_columns_entail_wit_3 : submatrix_columns_entail_wit_3.
Axiom proof_of_submatrix_columns_entail_wit_4 : submatrix_columns_entail_wit_4.
Axiom proof_of_submatrix_columns_entail_wit_5 : submatrix_columns_entail_wit_5.
Axiom proof_of_submatrix_columns_entail_wit_6 : submatrix_columns_entail_wit_6.
Axiom proof_of_submatrix_columns_entail_wit_7 : submatrix_columns_entail_wit_7.
Axiom proof_of_submatrix_columns_entail_wit_8 : submatrix_columns_entail_wit_8.
Axiom proof_of_submatrix_columns_entail_wit_9 : submatrix_columns_entail_wit_9.
Axiom proof_of_submatrix_columns_entail_wit_10 : submatrix_columns_entail_wit_10.
Axiom proof_of_submatrix_columns_entail_wit_11 : submatrix_columns_entail_wit_11.
Axiom proof_of_submatrix_columns_entail_wit_12 : submatrix_columns_entail_wit_12.
Axiom proof_of_submatrix_columns_entail_wit_13 : submatrix_columns_entail_wit_13.
Axiom proof_of_submatrix_columns_entail_wit_14 : submatrix_columns_entail_wit_14.
Axiom proof_of_submatrix_columns_entail_wit_15 : submatrix_columns_entail_wit_15.
Axiom proof_of_submatrix_columns_entail_wit_16 : submatrix_columns_entail_wit_16.
Axiom proof_of_submatrix_columns_entail_wit_17 : submatrix_columns_entail_wit_17.
Axiom proof_of_submatrix_columns_entail_wit_18_1 : submatrix_columns_entail_wit_18_1.
Axiom proof_of_submatrix_columns_entail_wit_18_2 : submatrix_columns_entail_wit_18_2.
Axiom proof_of_submatrix_columns_entail_wit_19 : submatrix_columns_entail_wit_19.
Axiom proof_of_submatrix_columns_entail_wit_20 : submatrix_columns_entail_wit_20.
Axiom proof_of_submatrix_columns_entail_wit_21 : submatrix_columns_entail_wit_21.
Axiom proof_of_submatrix_columns_entail_wit_22_1 : submatrix_columns_entail_wit_22_1.
Axiom proof_of_submatrix_columns_entail_wit_22_2 : submatrix_columns_entail_wit_22_2.
Axiom proof_of_submatrix_columns_return_wit_1 : submatrix_columns_return_wit_1.
Axiom proof_of_submatrix_columns_partial_solve_wit_1 : submatrix_columns_partial_solve_wit_1.
Axiom proof_of_submatrix_columns_partial_solve_wit_2 : submatrix_columns_partial_solve_wit_2.
Axiom proof_of_submatrix_columns_partial_solve_wit_3 : submatrix_columns_partial_solve_wit_3.
Axiom proof_of_submatrix_columns_partial_solve_wit_4 : submatrix_columns_partial_solve_wit_4.
Axiom proof_of_submatrix_columns_partial_solve_wit_5_pure : submatrix_columns_partial_solve_wit_5_pure.
Axiom proof_of_submatrix_columns_partial_solve_wit_5 : submatrix_columns_partial_solve_wit_5.
Axiom proof_of_submatrix_columns_partial_solve_wit_6 : submatrix_columns_partial_solve_wit_6.
Axiom proof_of_submatrix_columns_partial_solve_wit_7 : submatrix_columns_partial_solve_wit_7.
Axiom proof_of_submatrix_columns_partial_solve_wit_8 : submatrix_columns_partial_solve_wit_8.
Axiom proof_of_submatrix_columns_partial_solve_wit_9 : submatrix_columns_partial_solve_wit_9.
Axiom proof_of_submatrix_columns_partial_solve_wit_10 : submatrix_columns_partial_solve_wit_10.
Axiom proof_of_submatrix_columns_partial_solve_wit_11_pure : submatrix_columns_partial_solve_wit_11_pure.
Axiom proof_of_submatrix_columns_partial_solve_wit_11 : submatrix_columns_partial_solve_wit_11.
Axiom proof_of_submatrix_columns_partial_solve_wit_12 : submatrix_columns_partial_solve_wit_12.
Axiom proof_of_submatrix_columns_partial_solve_wit_13 : submatrix_columns_partial_solve_wit_13.
Axiom proof_of_submatrix_columns_partial_solve_wit_14 : submatrix_columns_partial_solve_wit_14.
Axiom proof_of_submatrix_columns_partial_solve_wit_15 : submatrix_columns_partial_solve_wit_15.
Axiom proof_of_submatrix_columns_partial_solve_wit_16 : submatrix_columns_partial_solve_wit_16.
Axiom proof_of_submatrix_columns_partial_solve_wit_17 : submatrix_columns_partial_solve_wit_17.
Axiom proof_of_submatrix_columns_partial_solve_wit_18 : submatrix_columns_partial_solve_wit_18.
Axiom proof_of_submatrix_columns_partial_solve_wit_19 : submatrix_columns_partial_solve_wit_19.
Axiom proof_of_submatrix_columns_partial_solve_wit_20 : submatrix_columns_partial_solve_wit_20.
Axiom proof_of_submatrix_safety_wit_1 : submatrix_safety_wit_1.
Axiom proof_of_submatrix_safety_wit_2 : submatrix_safety_wit_2.
Axiom proof_of_submatrix_safety_wit_3 : submatrix_safety_wit_3.
Axiom proof_of_submatrix_safety_wit_4 : submatrix_safety_wit_4.
Axiom proof_of_submatrix_safety_wit_5 : submatrix_safety_wit_5.
Axiom proof_of_submatrix_safety_wit_6 : submatrix_safety_wit_6.
Axiom proof_of_submatrix_safety_wit_7 : submatrix_safety_wit_7.
Axiom proof_of_submatrix_safety_wit_8 : submatrix_safety_wit_8.
Axiom proof_of_submatrix_safety_wit_9 : submatrix_safety_wit_9.
Axiom proof_of_submatrix_safety_wit_10 : submatrix_safety_wit_10.
Axiom proof_of_submatrix_safety_wit_11 : submatrix_safety_wit_11.
Axiom proof_of_submatrix_safety_wit_12 : submatrix_safety_wit_12.
Axiom proof_of_submatrix_safety_wit_13 : submatrix_safety_wit_13.
Axiom proof_of_submatrix_safety_wit_14 : submatrix_safety_wit_14.
Axiom proof_of_submatrix_safety_wit_15 : submatrix_safety_wit_15.
Axiom proof_of_submatrix_safety_wit_16 : submatrix_safety_wit_16.
Axiom proof_of_submatrix_safety_wit_17 : submatrix_safety_wit_17.
Axiom proof_of_submatrix_safety_wit_18 : submatrix_safety_wit_18.
Axiom proof_of_submatrix_safety_wit_19 : submatrix_safety_wit_19.
Axiom proof_of_submatrix_safety_wit_20 : submatrix_safety_wit_20.
Axiom proof_of_submatrix_safety_wit_21 : submatrix_safety_wit_21.
Axiom proof_of_submatrix_safety_wit_22 : submatrix_safety_wit_22.
Axiom proof_of_submatrix_safety_wit_23 : submatrix_safety_wit_23.
Axiom proof_of_submatrix_safety_wit_24 : submatrix_safety_wit_24.
Axiom proof_of_submatrix_safety_wit_25 : submatrix_safety_wit_25.
Axiom proof_of_submatrix_safety_wit_26 : submatrix_safety_wit_26.
Axiom proof_of_submatrix_safety_wit_27 : submatrix_safety_wit_27.
Axiom proof_of_submatrix_safety_wit_28 : submatrix_safety_wit_28.
Axiom proof_of_submatrix_safety_wit_29 : submatrix_safety_wit_29.
Axiom proof_of_submatrix_safety_wit_30 : submatrix_safety_wit_30.
Axiom proof_of_submatrix_safety_wit_31 : submatrix_safety_wit_31.
Axiom proof_of_submatrix_safety_wit_32 : submatrix_safety_wit_32.
Axiom proof_of_submatrix_safety_wit_33 : submatrix_safety_wit_33.
Axiom proof_of_submatrix_entail_wit_1 : submatrix_entail_wit_1.
Axiom proof_of_submatrix_entail_wit_2 : submatrix_entail_wit_2.
Axiom proof_of_submatrix_entail_wit_3 : submatrix_entail_wit_3.
Axiom proof_of_submatrix_entail_wit_4_1 : submatrix_entail_wit_4_1.
Axiom proof_of_submatrix_entail_wit_4_2 : submatrix_entail_wit_4_2.
Axiom proof_of_submatrix_entail_wit_5 : submatrix_entail_wit_5.
Axiom proof_of_submatrix_entail_wit_6 : submatrix_entail_wit_6.
Axiom proof_of_submatrix_entail_wit_7 : submatrix_entail_wit_7.
Axiom proof_of_submatrix_entail_wit_8_1 : submatrix_entail_wit_8_1.
Axiom proof_of_submatrix_entail_wit_8_2 : submatrix_entail_wit_8_2.
Axiom proof_of_submatrix_return_wit_1 : submatrix_return_wit_1.
Axiom proof_of_submatrix_partial_solve_wit_1 : submatrix_partial_solve_wit_1.
Axiom proof_of_submatrix_partial_solve_wit_2 : submatrix_partial_solve_wit_2.
Axiom proof_of_submatrix_partial_solve_wit_3 : submatrix_partial_solve_wit_3.
Axiom proof_of_submatrix_partial_solve_wit_4 : submatrix_partial_solve_wit_4.
Axiom proof_of_submatrix_partial_solve_wit_5 : submatrix_partial_solve_wit_5.
Axiom proof_of_submatrix_partial_solve_wit_6 : submatrix_partial_solve_wit_6.
Axiom proof_of_submatrix_partial_solve_wit_7 : submatrix_partial_solve_wit_7.

End VC_Correct.
