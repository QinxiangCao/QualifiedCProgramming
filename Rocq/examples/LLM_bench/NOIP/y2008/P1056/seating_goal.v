From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1056 Require Import seating_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1056 Require Import seating_c_program_spec.
Import seating_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1056.seating_lib.
Local Open Scope sac_scope.

(*----- Function seat_counts -----*)

Definition seat_counts_safety_wit_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : (SeatValidPairs m n d ps )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.undef_full row (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition seat_counts_safety_wit_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH8 : (0 <= i)) (PreH9 : (i <= (m - 1 ))) (PreH10 : (((@Zlength Z) (rs)) = i)) (PreH11 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.seg row 0 i rs )
  **  (IntArray.undef_seg row i (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  “ ((m - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m - 1 )) ”
.

Definition seat_counts_safety_wit_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH8 : (0 <= i)) (PreH9 : (i <= (m - 1 ))) (PreH10 : (((@Zlength Z) (rs)) = i)) (PreH11 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.seg row 0 i rs )
  **  (IntArray.undef_seg row i (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_4 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i < (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.seg row 0 i rs )
  **  (IntArray.undef_seg row i (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition seat_counts_safety_wit_5 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i < (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  (IntArray.seg row 0 (i + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (i + 1 ) (m - 1 ) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition seat_counts_safety_wit_6 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i < (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  (IntArray.seg row 0 (i + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (i + 1 ) (m - 1 ) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_7 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i >= (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.seg row 0 i rs )
  **  (IntArray.undef_seg row i (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition seat_counts_safety_wit_8 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH8 : (0 <= i)) (PreH9 : (i <= (n - 1 ))) (PreH10 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH11 : (((@Zlength Z) (cs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.seg col 0 i cs )
  **  (IntArray.undef_seg col i (n - 1 ) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition seat_counts_safety_wit_9 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH8 : (0 <= i)) (PreH9 : (i <= (n - 1 ))) (PreH10 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH11 : (((@Zlength Z) (cs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.seg col 0 i cs )
  **  (IntArray.undef_seg col i (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_10 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.seg col 0 i cs )
  **  (IntArray.undef_seg col i (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition seat_counts_safety_wit_11 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  (IntArray.seg col 0 (i + 1 ) ((@app Z) (cs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg col (i + 1 ) (n - 1 ) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition seat_counts_safety_wit_12 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  (IntArray.seg col 0 (i + 1 ) ((@app Z) (cs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg col (i + 1 ) (n - 1 ) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_13 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.seg col 0 i cs )
  **  (IntArray.undef_seg col i (n - 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition seat_counts_safety_wit_14 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((4 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * i )) ”
.

Definition seat_counts_safety_wit_15 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition seat_counts_safety_wit_16 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (((4 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((4 * i ) + 1 )) ”
.

Definition seat_counts_safety_wit_17 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((4 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * i )) ”
.

Definition seat_counts_safety_wit_18 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition seat_counts_safety_wit_19 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_20 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "p" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "y" ) )) # Int  |-> (Znth ((4 * i ) + 1 ) ps 0))
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (((4 * i ) + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((4 * i ) + 2 )) ”
.

Definition seat_counts_safety_wit_21 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "p" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "y" ) )) # Int  |-> (Znth ((4 * i ) + 1 ) ps 0))
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((4 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * i )) ”
.

Definition seat_counts_safety_wit_22 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "p" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "y" ) )) # Int  |-> (Znth ((4 * i ) + 1 ) ps 0))
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition seat_counts_safety_wit_23 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "p" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "y" ) )) # Int  |-> (Znth ((4 * i ) + 1 ) ps 0))
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition seat_counts_safety_wit_24 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "q" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "p" ) )) # Int  |-> (Znth ((4 * i ) + 2 ) ps 0))
  **  ((( &( "y" ) )) # Int  |-> (Znth ((4 * i ) + 1 ) ps 0))
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (((4 * i ) + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((4 * i ) + 3 )) ”
.

Definition seat_counts_safety_wit_25 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "q" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "p" ) )) # Int  |-> (Znth ((4 * i ) + 2 ) ps 0))
  **  ((( &( "y" ) )) # Int  |-> (Znth ((4 * i ) + 1 ) ps 0))
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((4 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * i )) ”
.

Definition seat_counts_safety_wit_26 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "q" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "p" ) )) # Int  |-> (Znth ((4 * i ) + 2 ) ps 0))
  **  ((( &( "y" ) )) # Int  |-> (Znth ((4 * i ) + 1 ) ps 0))
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition seat_counts_safety_wit_27 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "q" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  ((( &( "p" ) )) # Int  |-> (Znth ((4 * i ) + 2 ) ps 0))
  **  ((( &( "y" ) )) # Int  |-> (Znth ((4 * i ) + 1 ) ps 0))
  **  ((( &( "x" ) )) # Int  |-> (Znth (4 * i ) ps 0))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition seat_counts_safety_wit_28 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x <> p)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i < d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH14 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH15 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH16 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH17 : (1 <= x)) (PreH18 : (x <= m)) (PreH19 : (1 <= p)) (PreH20 : (p <= m)) (PreH21 : (1 <= y)) (PreH22 : (y <= n)) (PreH23 : (1 <= q)) (PreH24 : (q <= n)) (PreH25 : (x = p)) (PreH26 : ((q + 1 ) = y)) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ False ”
.

Definition seat_counts_safety_wit_29 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x <> p)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i < d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH14 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH15 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH16 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH17 : (1 <= x)) (PreH18 : (x <= m)) (PreH19 : (1 <= p)) (PreH20 : (p <= m)) (PreH21 : (1 <= y)) (PreH22 : (y <= n)) (PreH23 : (1 <= q)) (PreH24 : (q <= n)) (PreH25 : (x = p)) (PreH26 : ((y + 1 ) = q)) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ False ”
.

Definition seat_counts_safety_wit_30 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x = p)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i < d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH14 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH15 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH16 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH17 : (1 <= x)) (PreH18 : (x <= m)) (PreH19 : (1 <= p)) (PreH20 : (p <= m)) (PreH21 : (1 <= y)) (PreH22 : (y <= n)) (PreH23 : (1 <= q)) (PreH24 : (q <= n)) (PreH25 : (y = q)) (PreH26 : ((p + 1 ) = x)) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ False ”
.

Definition seat_counts_safety_wit_31 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x = p)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i < d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH14 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH15 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH16 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH17 : (1 <= x)) (PreH18 : (x <= m)) (PreH19 : (1 <= p)) (PreH20 : (p <= m)) (PreH21 : (1 <= y)) (PreH22 : (y <= n)) (PreH23 : (1 <= q)) (PreH24 : (q <= n)) (PreH25 : (y = q)) (PreH26 : ((x + 1 ) = p)) (PreH27 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ False ”
.

Definition seat_counts_safety_wit_32 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ False ”
.

Definition seat_counts_safety_wit_33 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ False ”
.

Definition seat_counts_safety_wit_34 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((y - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition seat_counts_safety_wit_35 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_36 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((q - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q - 1 )) ”
.

Definition seat_counts_safety_wit_37 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_38 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (y - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (((Znth (y - 1 ) cs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (y - 1 ) cs 0) + 1 )) ”
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (y - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (((Znth (y - 1 ) cs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (y - 1 ) cs 0) + 1 )) ”
).

Definition seat_counts_safety_wit_38_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (y - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (((Znth (y - 1 ) cs 0) + 1 ) <= INT_MAX) ”
.

Definition seat_counts_safety_wit_38_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (y - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ ((INT_MIN) <= ((Znth (y - 1 ) cs 0) + 1 )) ”
.

Definition seat_counts_safety_wit_39 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (y - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_40 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (q - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (((Znth (q - 1 ) cs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (q - 1 ) cs 0) + 1 )) ”
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (q - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (((Znth (q - 1 ) cs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (q - 1 ) cs 0) + 1 )) ”
).

Definition seat_counts_safety_wit_40_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (q - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (((Znth (q - 1 ) cs 0) + 1 ) <= INT_MAX) ”
.

Definition seat_counts_safety_wit_40_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (q - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ ((INT_MIN) <= ((Znth (q - 1 ) cs 0) + 1 )) ”
.

Definition seat_counts_safety_wit_41 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (q - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_42 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ False ”
.

Definition seat_counts_safety_wit_43 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ False ”
.

Definition seat_counts_safety_wit_44 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((x - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition seat_counts_safety_wit_45 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_46 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((p - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p - 1 )) ”
.

Definition seat_counts_safety_wit_47 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |->_)
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_48 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (x - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (((Znth (x - 1 ) rs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (x - 1 ) rs 0) + 1 )) ”
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (x - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (((Znth (x - 1 ) rs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (x - 1 ) rs 0) + 1 )) ”
).

Definition seat_counts_safety_wit_48_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (x - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (((Znth (x - 1 ) rs 0) + 1 ) <= INT_MAX) ”
.

Definition seat_counts_safety_wit_48_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (x - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((INT_MIN) <= ((Znth (x - 1 ) rs 0) + 1 )) ”
.

Definition seat_counts_safety_wit_49 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (x - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_50 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (p - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (((Znth (p - 1 ) rs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (p - 1 ) rs 0) + 1 )) ”
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (p - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (((Znth (p - 1 ) rs 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (p - 1 ) rs 0) + 1 )) ”
).

Definition seat_counts_safety_wit_50_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (p - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (((Znth (p - 1 ) rs 0) + 1 ) <= INT_MAX) ”
.

Definition seat_counts_safety_wit_50_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (p - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((INT_MIN) <= ((Znth (p - 1 ) rs 0) + 1 )) ”
.

Definition seat_counts_safety_wit_51 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (p - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_52 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) ((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (y - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition seat_counts_safety_wit_53 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) ((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (y - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_54 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) ((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (q - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition seat_counts_safety_wit_55 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) ((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (q - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_56 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) ((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (x - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition seat_counts_safety_wit_57 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) ((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (x - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_safety_wit_58 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) ((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (p - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition seat_counts_safety_wit_59 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) ((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs)) )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "cut" ) )) # Int  |-> (p - 1 ))
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_counts_entail_wit_1 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : (SeatValidPairs m n d ps )),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.undef_full row (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  EX (rs: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (m - 1 )) ”
  &&  “ (((@Zlength Z) (rs)) = 0) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 0)) -> (((@Znth Z) (t) (rs) (0)) = 0)) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.seg row 0 0 rs )
  **  (IntArray.undef_seg row 0 (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : (SeatValidPairs m n d ps )),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < 0)) -> (((@Znth Z) (t) ((@nil Z)) (0)) = 0)) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  emp
).

Definition seat_counts_entail_wit_1_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : (SeatValidPairs m n d ps )),
  forall (t : Z), (((0 <= t) /\ (t < 0)) -> (((@Znth Z) (t) ((@nil Z)) (0)) = 0))
.

Definition seat_counts_entail_wit_1_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : (SeatValidPairs m n d ps )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition seat_counts_entail_wit_1_split_goal_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= d)) (PreH6 : (d <= 2000)) (PreH7 : (SeatValidPairs m n d ps )),
  forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))
.

Definition seat_counts_entail_wit_2 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i < (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  (IntArray.seg row 0 (i + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (i + 1 ) (m - 1 ) )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  EX (rs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (m - 1 )) ”
  &&  “ (((@Zlength Z) (rs_2)) = (i + 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> (((@Znth Z) (t) (rs_2) (0)) = 0)) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.seg row 0 (i + 1 ) rs_2 )
  **  (IntArray.undef_seg row (i + 1 ) (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i < (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> (((@Znth Z) (t) (((@app Z) (rs) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) ”
  &&  “ (((@Zlength Z) (((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition seat_counts_entail_wit_2_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i < (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> (((@Znth Z) (t) (((@app Z) (rs) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))
.

Definition seat_counts_entail_wit_2_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i < (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  (((@Zlength Z) (((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition seat_counts_entail_wit_3 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i >= (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.seg row 0 i rs )
  **  (IntArray.undef_seg row i (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  EX (rs_2: (@list Z))  (cs: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = 0) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs_2) (0)) = 0)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 0)) -> (((@Znth Z) (t) (cs) (0)) = 0)) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.seg col 0 0 cs )
  **  (IntArray.undef_seg col 0 (n - 1 ) )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i >= (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < 0)) -> (((@Znth Z) (t) ((@nil Z)) (0)) = 0)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0)) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition seat_counts_entail_wit_3_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i >= (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  forall (t : Z), (((0 <= t) /\ (t < 0)) -> (((@Znth Z) (t) ((@nil Z)) (0)) = 0))
.

Definition seat_counts_entail_wit_3_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i >= (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))
.

Definition seat_counts_entail_wit_3_split_goal_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i >= (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition seat_counts_entail_wit_4 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  (IntArray.seg col 0 (i + 1 ) ((@app Z) (cs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg col (i + 1 ) (n - 1 ) )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (i + 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs_2) (0)) = 0)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> (((@Znth Z) (t) (cs_2) (0)) = 0)) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.seg col 0 (i + 1 ) cs_2 )
  **  (IntArray.undef_seg col (i + 1 ) (n - 1 ) )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> (((@Znth Z) (t) (((@app Z) (cs) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) ”
  &&  “ (((@Zlength Z) (((@app Z) (cs) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition seat_counts_entail_wit_4_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> (((@Znth Z) (t) (((@app Z) (cs) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))
.

Definition seat_counts_entail_wit_4_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  (((@Zlength Z) (((@app Z) (cs) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition seat_counts_entail_wit_5 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.seg col 0 i cs )
  **  (IntArray.undef_seg col i (n - 1 ) )
|--
  EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= d) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) (0) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= 0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) (0) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= 0))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (0) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= 0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (0) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= 0))) ”
  &&  emp
).

Definition seat_counts_entail_wit_5_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (0) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= 0)))
.

Definition seat_counts_entail_wit_5_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (0) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= 0)))
.

Definition seat_counts_entail_wit_6 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  (EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ ((Znth (4 * i ) ps 0) = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 2 ) ps 0) = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 3 ) ps 0) = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= (Znth (4 * i ) ps 0)) ”
  &&  “ ((Znth (4 * i ) ps 0) <= m) ”
  &&  “ (1 <= (Znth ((4 * i ) + 2 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 2 ) ps 0) <= m) ”
  &&  “ (1 <= (Znth ((4 * i ) + 1 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) <= n) ”
  &&  “ (1 <= (Znth ((4 * i ) + 3 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 3 ) ps 0) <= n) ”
  &&  “ ((Znth (4 * i ) ps 0) = (Znth ((4 * i ) + 2 ) ps 0)) ”
  &&  “ (((Znth ((4 * i ) + 3 ) ps 0) + 1 ) = (Znth ((4 * i ) + 1 ) ps 0)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= i))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 ))
  ||
  (EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ ((Znth (4 * i ) ps 0) = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 2 ) ps 0) = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 3 ) ps 0) = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= (Znth (4 * i ) ps 0)) ”
  &&  “ ((Znth (4 * i ) ps 0) <= m) ”
  &&  “ (1 <= (Znth ((4 * i ) + 2 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 2 ) ps 0) <= m) ”
  &&  “ (1 <= (Znth ((4 * i ) + 1 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) <= n) ”
  &&  “ (1 <= (Znth ((4 * i ) + 3 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 3 ) ps 0) <= n) ”
  &&  “ ((Znth (4 * i ) ps 0) = (Znth ((4 * i ) + 2 ) ps 0)) ”
  &&  “ (((Znth ((4 * i ) + 1 ) ps 0) + 1 ) = (Znth ((4 * i ) + 3 ) ps 0)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= i))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 ))
  ||
  (EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ ((Znth (4 * i ) ps 0) = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 2 ) ps 0) = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 3 ) ps 0) = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= (Znth (4 * i ) ps 0)) ”
  &&  “ ((Znth (4 * i ) ps 0) <= m) ”
  &&  “ (1 <= (Znth ((4 * i ) + 2 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 2 ) ps 0) <= m) ”
  &&  “ (1 <= (Znth ((4 * i ) + 1 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) <= n) ”
  &&  “ (1 <= (Znth ((4 * i ) + 3 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 3 ) ps 0) <= n) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) = (Znth ((4 * i ) + 3 ) ps 0)) ”
  &&  “ (((Znth ((4 * i ) + 2 ) ps 0) + 1 ) = (Znth (4 * i ) ps 0)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= i))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 ))
  ||
  (EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ ((Znth (4 * i ) ps 0) = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 2 ) ps 0) = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ ((Znth ((4 * i ) + 3 ) ps 0) = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= (Znth (4 * i ) ps 0)) ”
  &&  “ ((Znth (4 * i ) ps 0) <= m) ”
  &&  “ (1 <= (Znth ((4 * i ) + 2 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 2 ) ps 0) <= m) ”
  &&  “ (1 <= (Znth ((4 * i ) + 1 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) <= n) ”
  &&  “ (1 <= (Znth ((4 * i ) + 3 ) ps 0)) ”
  &&  “ ((Znth ((4 * i ) + 3 ) ps 0) <= n) ”
  &&  “ ((Znth ((4 * i ) + 1 ) ps 0) = (Znth ((4 * i ) + 3 ) ps 0)) ”
  &&  “ (((Znth (4 * i ) ps 0) + 1 ) = (Znth ((4 * i ) + 2 ) ps 0)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= i))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 ))
.

Definition seat_counts_entail_wit_7_1 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) ((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs)) )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= d) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= (i + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= (i + 1 )))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs))) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs))) (0)))) /\ (((@Znth Z) (t) (((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs))) (0)) <= (i + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= (i + 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs)))) = (n - 1 )) ”
  &&  emp
).

Definition seat_counts_entail_wit_7_1_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs))) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs))) (0)))) /\ (((@Znth Z) (t) (((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs))) (0)) <= (i + 1 ))))
.

Definition seat_counts_entail_wit_7_1_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= (i + 1 ))))
.

Definition seat_counts_entail_wit_7_1_split_goal_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (((@Zlength Z) (((@replace_Znth Z) ((y - 1 )) (((Znth (y - 1 ) cs 0) + 1 )) (cs)))) = (n - 1 ))
.

Definition seat_counts_entail_wit_7_2 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) ((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs)) )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= d) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= (i + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= (i + 1 )))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs))) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs))) (0)))) /\ (((@Znth Z) (t) (((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs))) (0)) <= (i + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= (i + 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs)))) = (n - 1 )) ”
  &&  emp
).

Definition seat_counts_entail_wit_7_2_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs))) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs))) (0)))) /\ (((@Znth Z) (t) (((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs))) (0)) <= (i + 1 ))))
.

Definition seat_counts_entail_wit_7_2_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= (i + 1 ))))
.

Definition seat_counts_entail_wit_7_2_split_goal_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (((@Zlength Z) (((@replace_Znth Z) ((q - 1 )) (((Znth (q - 1 ) cs 0) + 1 )) (cs)))) = (n - 1 ))
.

Definition seat_counts_entail_wit_7_3 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) ((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs)) )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= d) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= (i + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= (i + 1 )))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= (i + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs))) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs))) (0)))) /\ (((@Znth Z) (t) (((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs))) (0)) <= (i + 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs)))) = (m - 1 )) ”
  &&  emp
).

Definition seat_counts_entail_wit_7_3_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= (i + 1 ))))
.

Definition seat_counts_entail_wit_7_3_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs))) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs))) (0)))) /\ (((@Znth Z) (t) (((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs))) (0)) <= (i + 1 ))))
.

Definition seat_counts_entail_wit_7_3_split_goal_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (((@Zlength Z) (((@replace_Znth Z) ((x - 1 )) (((Znth (x - 1 ) rs 0) + 1 )) (rs)))) = (m - 1 ))
.

Definition seat_counts_entail_wit_7_4 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) ((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs)) )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= d) ”
  &&  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= (i + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= (i + 1 )))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= (i + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs))) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs))) (0)))) /\ (((@Znth Z) (t) (((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs))) (0)) <= (i + 1 )))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs)))) = (m - 1 )) ”
  &&  emp
).

Definition seat_counts_entail_wit_7_4_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= (i + 1 ))))
.

Definition seat_counts_entail_wit_7_4_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs))) (0)) = (SeatRowCount (ps) ((i + 1 )) (t))) /\ (0 <= ((@Znth Z) (t) (((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs))) (0)))) /\ (((@Znth Z) (t) (((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs))) (0)) <= (i + 1 ))))
.

Definition seat_counts_entail_wit_7_4_split_goal_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (((@Zlength Z) (((@replace_Znth Z) ((p - 1 )) (((Znth (p - 1 ) rs 0) + 1 )) (rs)))) = (m - 1 ))
.

Definition seat_counts_return_wit_1 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i >= d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  EX (rs_2: (@list Z))  (cs_2: (@list Z)) ,
  “ (((@Zlength Z) (rs_2)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs_2)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs_2) (0)))) /\ (((@Znth Z) (t) (rs_2) (0)) <= d))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs_2) (0)))) /\ (((@Znth Z) (t) (cs_2) (0)) <= d))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i >= d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d))) ”
  &&  emp
).

Definition seat_counts_return_wit_1_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i >= d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))
.

Definition seat_counts_return_wit_1_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i >= d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))
.

Definition seat_counts_partial_solve_wit_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (i: Z)  (PreH1 : (i < (m - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (m - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = i)) (PreH12 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.seg row 0 i rs )
  **  (IntArray.undef_seg row i (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
|--
  “ (i < (m - 1 )) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (m - 1 )) ”
  &&  “ (((@Zlength Z) (rs)) = i) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (rs) (0)) = 0)) ”
  &&  (((row + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg row (i + 1 ) (m - 1 ) )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.seg row 0 i rs )
  **  (IntArray.undef_full col (n - 1 ) )
.

Definition seat_counts_partial_solve_wit_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= (n - 1 ))) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = i)) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.seg col 0 i cs )
  **  (IntArray.undef_seg col i (n - 1 ) )
|--
  “ (i < (n - 1 )) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = i) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = 0)) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> (((@Znth Z) (t) (cs) (0)) = 0)) ”
  &&  (((col + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg col (i + 1 ) (n - 1 ) )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.seg col 0 i cs )
.

Definition seat_counts_partial_solve_wit_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (i < d) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((pairs + ((4 * i ) * sizeof(INT)))) # Int  |-> (Znth (4 * i ) ps 0))
  **  (IntArray.missing_i pairs (4 * i ) 0 (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
.

Definition seat_counts_partial_solve_wit_4 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (i < d) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((pairs + (((4 * i ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((4 * i ) + 1 ) ps 0))
  **  (IntArray.missing_i pairs ((4 * i ) + 1 ) 0 (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
.

Definition seat_counts_partial_solve_wit_5 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (i < d) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((pairs + (((4 * i ) + 2 ) * sizeof(INT)))) # Int  |-> (Znth ((4 * i ) + 2 ) ps 0))
  **  (IntArray.missing_i pairs ((4 * i ) + 2 ) 0 (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
.

Definition seat_counts_partial_solve_wit_6 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z)  (PreH1 : (i < d)) (PreH2 : (2 <= m)) (PreH3 : (m <= 1000)) (PreH4 : (2 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= d)) (PreH7 : (d <= 2000)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH9 : (0 <= i)) (PreH10 : (i <= d)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (i < d) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((pairs + (((4 * i ) + 3 ) * sizeof(INT)))) # Int  |-> (Znth ((4 * i ) + 3 ) ps 0))
  **  (IntArray.missing_i pairs ((4 * i ) + 3 ) 0 (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
.

Definition seat_counts_partial_solve_wit_7 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (y < q) ”
  &&  “ (x = p) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ (x = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= m) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= n) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= n) ”
  &&  “ (x = p) ”
  &&  “ ((y + 1 ) = q) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((col + ((y - 1 ) * sizeof(INT)))) # Int  |-> (Znth (y - 1 ) cs 0))
  **  (IntArray.missing_i col (y - 1 ) 0 (n - 1 ) cs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
.

Definition seat_counts_partial_solve_wit_8 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y < q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((y + 1 ) = q)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (y < q) ”
  &&  “ (x = p) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ (x = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= m) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= n) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= n) ”
  &&  “ (x = p) ”
  &&  “ ((y + 1 ) = q) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((col + ((y - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i col (y - 1 ) 0 (n - 1 ) cs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
.

Definition seat_counts_partial_solve_wit_9 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (y >= q) ”
  &&  “ (x = p) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ (x = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= m) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= n) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= n) ”
  &&  “ (x = p) ”
  &&  “ ((q + 1 ) = y) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((col + ((q - 1 ) * sizeof(INT)))) # Int  |-> (Znth (q - 1 ) cs 0))
  **  (IntArray.missing_i col (q - 1 ) 0 (n - 1 ) cs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
.

Definition seat_counts_partial_solve_wit_10 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (y >= q)) (PreH2 : (x = p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (x = p)) (PreH27 : ((q + 1 ) = y)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full col (n - 1 ) cs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
|--
  “ (y >= q) ”
  &&  “ (x = p) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ (x = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= m) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= n) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= n) ”
  &&  “ (x = p) ”
  &&  “ ((q + 1 ) = y) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((col + ((q - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i col (q - 1 ) 0 (n - 1 ) cs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
.

Definition seat_counts_partial_solve_wit_11 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (x < p) ”
  &&  “ (x <> p) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ (x = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= m) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= n) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= n) ”
  &&  “ (y = q) ”
  &&  “ ((x + 1 ) = p) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((row + ((x - 1 ) * sizeof(INT)))) # Int  |-> (Znth (x - 1 ) rs 0))
  **  (IntArray.missing_i row (x - 1 ) 0 (m - 1 ) rs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
.

Definition seat_counts_partial_solve_wit_12 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x < p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((x + 1 ) = p)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (x < p) ”
  &&  “ (x <> p) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ (x = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= m) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= n) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= n) ”
  &&  “ (y = q) ”
  &&  “ ((x + 1 ) = p) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((row + ((x - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i row (x - 1 ) 0 (m - 1 ) rs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
.

Definition seat_counts_partial_solve_wit_13 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (x >= p) ”
  &&  “ (x <> p) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ (x = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= m) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= n) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= n) ”
  &&  “ (y = q) ”
  &&  “ ((p + 1 ) = x) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((row + ((p - 1 ) * sizeof(INT)))) # Int  |-> (Znth (p - 1 ) rs 0))
  **  (IntArray.missing_i row (p - 1 ) 0 (m - 1 ) rs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
.

Definition seat_counts_partial_solve_wit_14 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (rs: (@list Z)) (cs: (@list Z)) (i: Z) (x: Z) (y: Z) (p: Z) (q: Z)  (PreH1 : (x >= p)) (PreH2 : (x <> p)) (PreH3 : (2 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (2 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (0 <= d)) (PreH8 : (d <= 2000)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0))))))))) (PreH10 : (0 <= i)) (PreH11 : (i < d)) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : (x = ((@Znth Z) ((4 * i )) (ps) (0)))) (PreH15 : (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0)))) (PreH16 : (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0)))) (PreH17 : (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0)))) (PreH18 : (1 <= x)) (PreH19 : (x <= m)) (PreH20 : (1 <= p)) (PreH21 : (p <= m)) (PreH22 : (1 <= y)) (PreH23 : (y <= n)) (PreH24 : (1 <= q)) (PreH25 : (q <= n)) (PreH26 : (y = q)) (PreH27 : ((p + 1 ) = x)) (PreH28 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i)))) (PreH29 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i)))),
  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
|--
  “ (x >= p) ”
  &&  “ (x <> p) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < d)) -> (((((((((1 <= ((@Znth Z) ((4 * t )) (ps) (0))) /\ (((@Znth Z) ((4 * t )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 1 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) <= n)) /\ (1 <= ((@Znth Z) (((4 * t ) + 2 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) <= m)) /\ (1 <= ((@Znth Z) (((4 * t ) + 3 )) (ps) (0)))) /\ (((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) <= n)) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) /\ (((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 3 )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 1 )) (ps) (0))))) \/ ((((@Znth Z) (((4 * t ) + 1 )) (ps) (0)) = ((@Znth Z) (((4 * t ) + 3 )) (ps) (0))) /\ (((((@Znth Z) ((4 * t )) (ps) (0)) + 1 ) = ((@Znth Z) (((4 * t ) + 2 )) (ps) (0))) \/ ((((@Znth Z) (((4 * t ) + 2 )) (ps) (0)) + 1 ) = ((@Znth Z) ((4 * t )) (ps) (0)))))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < d) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ (x = ((@Znth Z) ((4 * i )) (ps) (0))) ”
  &&  “ (y = ((@Znth Z) (((4 * i ) + 1 )) (ps) (0))) ”
  &&  “ (p = ((@Znth Z) (((4 * i ) + 2 )) (ps) (0))) ”
  &&  “ (q = ((@Znth Z) (((4 * i ) + 3 )) (ps) (0))) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= m) ”
  &&  “ (1 <= p) ”
  &&  “ (p <= m) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= n) ”
  &&  “ (1 <= q) ”
  &&  “ (q <= n) ”
  &&  “ (y = q) ”
  &&  “ ((p + 1 ) = x) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= i))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (i) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= i))) ”
  &&  (((row + ((p - 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i row (p - 1 ) 0 (m - 1 ) rs )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
.

(*----- Function seat_select -----*)

Definition seat_select_safety_wit_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 999)) (PreH3 : (0 <= k)) (PreH4 : (k <= n)) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full score n scores )
  **  (IntArray.undef_full selected n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition seat_select_safety_wit_2 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (flags)) = i)) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition seat_select_safety_wit_3 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (flags)) = i)) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  ((( &( "rank" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition seat_select_safety_wit_4 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) > (Znth i scores 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ ((rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rank + 1 )) ”
.

Definition seat_select_safety_wit_5 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) > (Znth i scores 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_select_safety_wit_6 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j < i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ ((rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rank + 1 )) ”
.

Definition seat_select_safety_wit_7 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j < i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_select_safety_wit_8 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) > (Znth i scores 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> (rank + 1 ))
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition seat_select_safety_wit_9 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) > (Znth i scores 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> (rank + 1 ))
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_select_safety_wit_10 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j < i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> (rank + 1 ))
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition seat_select_safety_wit_11 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j < i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> (rank + 1 ))
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_select_safety_wit_12 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) <> (Znth i scores 0))) (PreH2 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 999)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (((@Zlength Z) (flags)) = i)) (PreH14 : (0 <= rank)) (PreH15 : (rank <= j)) (PreH16 : (rank = (SeatRank (scores) (i) (j)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition seat_select_safety_wit_13 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) <> (Znth i scores 0))) (PreH2 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 999)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (((@Zlength Z) (flags)) = i)) (PreH14 : (0 <= rank)) (PreH15 : (rank <= j)) (PreH16 : (rank = (SeatRank (scores) (i) (j)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_select_safety_wit_14 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j >= i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition seat_select_safety_wit_15 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j >= i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_select_safety_wit_16 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank < k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_select_safety_wit_17 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank >= k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition seat_select_safety_wit_18 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank < k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.seg selected 0 (i + 1 ) ((@app Z) (flags) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg selected (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full score n scores )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition seat_select_safety_wit_19 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank < k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.seg selected 0 (i + 1 ) ((@app Z) (flags) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg selected (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full score n scores )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_select_safety_wit_20 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank >= k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.seg selected 0 (i + 1 ) ((@app Z) (flags) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg selected (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full score n scores )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition seat_select_safety_wit_21 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank >= k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.seg selected 0 (i + 1 ) ((@app Z) (flags) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg selected (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full score n scores )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_select_entail_wit_1 :=
(
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 999)) (PreH3 : (0 <= k)) (PreH4 : (k <= n)) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))),
  (IntArray.full score n scores )
  **  (IntArray.undef_full selected n )
|--
  EX (flags: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (flags)) = 0) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < 0)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0)))) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 0 flags )
  **  (IntArray.undef_seg selected 0 n )
) \/
(
forall (scores: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 999)) (PreH3 : (0 <= k)) (PreH4 : (k <= n)) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < 0)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) ((@nil Z)) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) ((@nil Z)) (0)) = 0)))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition seat_select_entail_wit_1_split_goal_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 999)) (PreH3 : (0 <= k)) (PreH4 : (k <= n)) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))),
  forall (t : Z), (((0 <= t) /\ (t < 0)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) ((@nil Z)) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) ((@nil Z)) (0)) = 0))))
.

Definition seat_select_entail_wit_1_split_goal_2 :=
forall (scores: (@list Z)) (n: Z) (k: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 999)) (PreH3 : (0 <= k)) (PreH4 : (k <= n)) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition seat_select_entail_wit_2 :=
(
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (flags)) = i)) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (flags_2)) = i) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = (SeatRank (scores) (i) (0))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags_2) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags_2) (0)) = 0)))) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags_2 )
  **  (IntArray.undef_seg selected i n )
) \/
(
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (flags)) = i)) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  TT && emp 
|--
  “ (0 = (SeatRank (scores) (i) (0))) ”
  &&  emp
).

Definition seat_select_entail_wit_2_split_goal_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (flags)) = i)) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (0 = (SeatRank (scores) (i) (0)))
.

Definition seat_select_entail_wit_3_1 :=
(
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) > (Znth i scores 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (flags_2)) = i) ”
  &&  “ (0 <= (rank + 1 )) ”
  &&  “ ((rank + 1 ) <= (j + 1 )) ”
  &&  “ ((rank + 1 ) = (SeatRank (scores) (i) ((j + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags_2) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags_2) (0)) = 0)))) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags_2 )
  **  (IntArray.undef_seg selected i n )
) \/
(
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) > (Znth i scores 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  TT && emp 
|--
  “ ((rank + 1 ) = (SeatRank (scores) (i) ((j + 1 )))) ”
  &&  emp
).

Definition seat_select_entail_wit_3_1_split_goal_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) > (Znth i scores 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  ((rank + 1 ) = (SeatRank (scores) (i) ((j + 1 ))))
.

Definition seat_select_entail_wit_3_2 :=
(
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j < i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (flags_2)) = i) ”
  &&  “ (0 <= (rank + 1 )) ”
  &&  “ ((rank + 1 ) <= (j + 1 )) ”
  &&  “ ((rank + 1 ) = (SeatRank (scores) (i) ((j + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags_2) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags_2) (0)) = 0)))) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags_2 )
  **  (IntArray.undef_seg selected i n )
) \/
(
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j < i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  TT && emp 
|--
  “ ((rank + 1 ) = (SeatRank (scores) (i) ((j + 1 )))) ”
  &&  emp
).

Definition seat_select_entail_wit_3_2_split_goal_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j < i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  ((rank + 1 ) = (SeatRank (scores) (i) ((j + 1 ))))
.

Definition seat_select_entail_wit_3_3 :=
(
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) <> (Znth i scores 0))) (PreH2 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 999)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (((@Zlength Z) (flags)) = i)) (PreH14 : (0 <= rank)) (PreH15 : (rank <= j)) (PreH16 : (rank = (SeatRank (scores) (i) (j)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (flags_2)) = i) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= (j + 1 )) ”
  &&  “ (rank = (SeatRank (scores) (i) ((j + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags_2) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags_2) (0)) = 0)))) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags_2 )
  **  (IntArray.undef_seg selected i n )
) \/
(
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) <> (Znth i scores 0))) (PreH2 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 999)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (((@Zlength Z) (flags)) = i)) (PreH14 : (0 <= rank)) (PreH15 : (rank <= j)) (PreH16 : (rank = (SeatRank (scores) (i) (j)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  TT && emp 
|--
  “ (rank = (SeatRank (scores) (i) ((j + 1 )))) ”
  &&  emp
).

Definition seat_select_entail_wit_3_3_split_goal_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) <> (Znth i scores 0))) (PreH2 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 999)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (((@Zlength Z) (flags)) = i)) (PreH14 : (0 <= rank)) (PreH15 : (rank <= j)) (PreH16 : (rank = (SeatRank (scores) (i) (j)))) (PreH17 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (rank = (SeatRank (scores) (i) ((j + 1 ))))
.

Definition seat_select_entail_wit_3_4 :=
(
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j >= i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (flags_2)) = i) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= (j + 1 )) ”
  &&  “ (rank = (SeatRank (scores) (i) ((j + 1 )))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags_2) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags_2) (0)) = 0)))) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags_2 )
  **  (IntArray.undef_seg selected i n )
) \/
(
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j >= i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  TT && emp 
|--
  “ (rank = (SeatRank (scores) (i) ((j + 1 )))) ”
  &&  emp
).

Definition seat_select_entail_wit_3_4_split_goal_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j >= i)) (PreH2 : ((Znth j scores 0) = (Znth i scores 0))) (PreH3 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH4 : (j < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 999)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (((@Zlength Z) (flags)) = i)) (PreH15 : (0 <= rank)) (PreH16 : (rank <= j)) (PreH17 : (rank = (SeatRank (scores) (i) (j)))) (PreH18 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (rank = (SeatRank (scores) (i) ((j + 1 ))))
.

Definition seat_select_entail_wit_4_1 :=
(
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank < k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.seg selected 0 (i + 1 ) ((@app Z) (flags) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg selected (i + 1 ) n )
  **  (IntArray.full score n scores )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (flags_2)) = (i + 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags_2) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags_2) (0)) = 0)))) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 (i + 1 ) flags_2 )
  **  (IntArray.undef_seg selected (i + 1 ) n )
) \/
(
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank < k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (((@app Z) (flags) (((@cons Z) (1) ((@nil Z)))))) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (((@app Z) (flags) (((@cons Z) (1) ((@nil Z)))))) (0)) = 0)))) ”
  &&  “ (((@Zlength Z) (((@app Z) (flags) (((@cons Z) (1) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition seat_select_entail_wit_4_1_split_goal_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank < k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (((@app Z) (flags) (((@cons Z) (1) ((@nil Z)))))) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (((@app Z) (flags) (((@cons Z) (1) ((@nil Z)))))) (0)) = 0))))
.

Definition seat_select_entail_wit_4_1_split_goal_2 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank < k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (((@Zlength Z) (((@app Z) (flags) (((@cons Z) (1) ((@nil Z))))))) = (i + 1 ))
.

Definition seat_select_entail_wit_4_2 :=
(
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank >= k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.seg selected 0 (i + 1 ) ((@app Z) (flags) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg selected (i + 1 ) n )
  **  (IntArray.full score n scores )
|--
  EX (flags_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (flags_2)) = (i + 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags_2) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags_2) (0)) = 0)))) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 (i + 1 ) flags_2 )
  **  (IntArray.undef_seg selected (i + 1 ) n )
) \/
(
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank >= k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (((@app Z) (flags) (((@cons Z) (0) ((@nil Z)))))) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (((@app Z) (flags) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)))) ”
  &&  “ (((@Zlength Z) (((@app Z) (flags) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition seat_select_entail_wit_4_2_split_goal_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank >= k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  forall (t : Z), (((0 <= t) /\ (t < (i + 1 ))) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (((@app Z) (flags) (((@cons Z) (0) ((@nil Z)))))) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (((@app Z) (flags) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))))
.

Definition seat_select_entail_wit_4_2_split_goal_2 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank >= k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (((@Zlength Z) (((@app Z) (flags) (((@cons Z) (0) ((@nil Z))))))) = (i + 1 ))
.

Definition seat_select_return_wit_1 :=
(
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (flags)) = i)) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  EX (flags_2: (@list Z)) ,
  “ (SeatBestCuts scores k flags_2 ) ”
  &&  (IntArray.full score n scores )
  **  (IntArray.full selected n flags_2 )
) \/
(
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (flags)) = i)) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  TT && emp 
|--
  “ (SeatBestCuts scores k flags ) ”
  &&  emp
).

Definition seat_select_return_wit_1_split_goal_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (flags: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (flags)) = i)) (PreH10 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (SeatBestCuts scores k flags )
.

Definition seat_select_partial_solve_wit_1 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (((@Zlength Z) (flags)) = i)) (PreH12 : (0 <= rank)) (PreH13 : (rank <= j)) (PreH14 : (rank = (SeatRank (scores) (i) (j)))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((@Zlength Z) (flags)) = i) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= j) ”
  &&  “ (rank = (SeatRank (scores) (i) (j))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0)))) ”
  &&  (((score + (j * sizeof(INT)))) # Int  |-> (Znth j scores 0))
  **  (IntArray.missing_i score j 0 n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
.

Definition seat_select_partial_solve_wit_2 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 999)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (((@Zlength Z) (flags)) = i)) (PreH12 : (0 <= rank)) (PreH13 : (rank <= j)) (PreH14 : (rank = (SeatRank (scores) (i) (j)))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((@Zlength Z) (flags)) = i) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= j) ”
  &&  “ (rank = (SeatRank (scores) (i) (j))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0)))) ”
  &&  (((score + (i * sizeof(INT)))) # Int  |-> (Znth i scores 0))
  **  (IntArray.missing_i score i 0 n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
.

Definition seat_select_partial_solve_wit_3 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ ((Znth j scores 0) <= (Znth i scores 0)) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((@Zlength Z) (flags)) = i) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= j) ”
  &&  “ (rank = (SeatRank (scores) (i) (j))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0)))) ”
  &&  (((score + (j * sizeof(INT)))) # Int  |-> (Znth j scores 0))
  **  (IntArray.missing_i score j 0 n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
.

Definition seat_select_partial_solve_wit_4 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : ((Znth j scores 0) <= (Znth i scores 0))) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ ((Znth j scores 0) <= (Znth i scores 0)) ”
  &&  “ (j < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((@Zlength Z) (flags)) = i) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= j) ”
  &&  “ (rank = (SeatRank (scores) (i) (j))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0)))) ”
  &&  (((score + (i * sizeof(INT)))) # Int  |-> (Znth i scores 0))
  **  (IntArray.missing_i score i 0 n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
.

Definition seat_select_partial_solve_wit_5 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank < k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (rank < k) ”
  &&  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((@Zlength Z) (flags)) = i) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= j) ”
  &&  “ (rank = (SeatRank (scores) (i) (j))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0)))) ”
  &&  (((selected + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg selected (i + 1 ) n )
  **  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
.

Definition seat_select_partial_solve_wit_6 :=
forall (scores: (@list Z)) (n: Z) (k: Z) (score: Z) (selected: Z) (flags: (@list Z)) (i: Z) (j: Z) (rank: Z)  (PreH1 : (rank >= k)) (PreH2 : (j >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 999)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (((@Zlength Z) (flags)) = i)) (PreH13 : (0 <= rank)) (PreH14 : (rank <= j)) (PreH15 : (rank = (SeatRank (scores) (i) (j)))) (PreH16 : forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0))))),
  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
  **  (IntArray.undef_seg selected i n )
|--
  “ (rank >= k) ”
  &&  “ (j >= n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (scores) (0))) /\ (((@Znth Z) (t) (scores) (0)) <= 2000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (((@Zlength Z) (flags)) = i) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= j) ”
  &&  “ (rank = (SeatRank (scores) (i) (j))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < i)) -> ((((SeatRank (scores) (t) (n)) < k) /\ (((@Znth Z) (t) (flags) (0)) = 1)) \/ ((k <= (SeatRank (scores) (t) (n))) /\ (((@Znth Z) (t) (flags) (0)) = 0)))) ”
  &&  (((selected + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg selected (i + 1 ) n )
  **  (IntArray.full score n scores )
  **  (IntArray.seg selected 0 i flags )
.

(*----- Function seat_solve -----*)

Definition seat_solve_safety_wit_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z))  (PreH1 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH2 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH3 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH5 : (2 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (0 <= k)) (PreH10 : (k < m)) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2000)) (PreH15 : (SeatValidPairs m n d ps )) (PreH16 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ ((m - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m - 1 )) ”
.

Definition seat_solve_safety_wit_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z))  (PreH1 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH2 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH3 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH5 : (2 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (0 <= k)) (PreH10 : (k < m)) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2000)) (PreH15 : (SeatValidPairs m n d ps )) (PreH16 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_solve_safety_wit_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z))  (PreH1 : (SeatBestCuts rs k flags )) (PreH2 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH3 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH6 : (2 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (0 <= k)) (PreH11 : (k < m)) (PreH12 : (0 <= l)) (PreH13 : (l < n)) (PreH14 : (0 <= d)) (PreH15 : (d <= 2000)) (PreH16 : (SeatValidPairs m n d ps )) (PreH17 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full horizontal (m - 1 ) flags )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition seat_solve_safety_wit_4 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z))  (PreH1 : (SeatBestCuts rs k flags )) (PreH2 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH3 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH6 : (2 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (0 <= k)) (PreH11 : (k < m)) (PreH12 : (0 <= l)) (PreH13 : (l < n)) (PreH14 : (0 <= d)) (PreH15 : (d <= 2000)) (PreH16 : (SeatValidPairs m n d ps )) (PreH17 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full horizontal (m - 1 ) flags )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition seat_solve_return_wit_1 :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z)) (flags_2: (@list Z))  (PreH1 : (SeatBestCuts cs l flags_2 )) (PreH2 : (SeatBestCuts rs k flags )) (PreH3 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH4 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH7 : (2 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (0 <= k)) (PreH12 : (k < m)) (PreH13 : (0 <= l)) (PreH14 : (l < n)) (PreH15 : (0 <= d)) (PreH16 : (d <= 2000)) (PreH17 : (SeatValidPairs m n d ps )) (PreH18 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full col (n - 1 ) cs )
  **  (IntArray.full vertical (n - 1 ) flags_2 )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full horizontal (m - 1 ) flags )
  **  (IntArray.full pairs (4 * d ) ps )
|--
  EX (rs_2: (@list Z))  (cs_2: (@list Z))  (hs: (@list Z))  (vs: (@list Z)) ,
  “ (SeatSpec m n k l d ps hs vs ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs_2) (0)) = (SeatRowCount (ps) (d) (t)))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((@Znth Z) (t) (cs_2) (0)) = (SeatColCount (ps) (d) (t)))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs_2 )
  **  (IntArray.full col (n - 1 ) cs_2 )
  **  (IntArray.full horizontal (m - 1 ) hs )
  **  (IntArray.full vertical (n - 1 ) vs )
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z)) (flags_2: (@list Z))  (PreH1 : (SeatBestCuts cs l flags_2 )) (PreH2 : (SeatBestCuts rs k flags )) (PreH3 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH4 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH7 : (2 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (0 <= k)) (PreH12 : (k < m)) (PreH13 : (0 <= l)) (PreH14 : (l < n)) (PreH15 : (0 <= d)) (PreH16 : (d <= 2000)) (PreH17 : (SeatValidPairs m n d ps )) (PreH18 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  TT && emp 
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t)))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t)))) ”
  &&  “ (SeatSpec m n k l d ps flags flags_2 ) ”
  &&  emp
).

Definition seat_solve_return_wit_1_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z)) (flags_2: (@list Z))  (PreH1 : (SeatBestCuts cs l flags_2 )) (PreH2 : (SeatBestCuts rs k flags )) (PreH3 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH4 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH7 : (2 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (0 <= k)) (PreH12 : (k < m)) (PreH13 : (0 <= l)) (PreH14 : (l < n)) (PreH15 : (0 <= d)) (PreH16 : (d <= 2000)) (PreH17 : (SeatValidPairs m n d ps )) (PreH18 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))))
.

Definition seat_solve_return_wit_1_split_goal_2 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z)) (flags_2: (@list Z))  (PreH1 : (SeatBestCuts cs l flags_2 )) (PreH2 : (SeatBestCuts rs k flags )) (PreH3 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH4 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH7 : (2 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (0 <= k)) (PreH12 : (k < m)) (PreH13 : (0 <= l)) (PreH14 : (l < n)) (PreH15 : (0 <= d)) (PreH16 : (d <= 2000)) (PreH17 : (SeatValidPairs m n d ps )) (PreH18 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))))
.

Definition seat_solve_return_wit_1_split_goal_3 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z)) (flags_2: (@list Z))  (PreH1 : (SeatBestCuts cs l flags_2 )) (PreH2 : (SeatBestCuts rs k flags )) (PreH3 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH4 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH6 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH7 : (2 <= m)) (PreH8 : (m <= 1000)) (PreH9 : (2 <= n)) (PreH10 : (n <= 1000)) (PreH11 : (0 <= k)) (PreH12 : (k < m)) (PreH13 : (0 <= l)) (PreH14 : (l < n)) (PreH15 : (0 <= d)) (PreH16 : (d <= 2000)) (PreH17 : (SeatValidPairs m n d ps )) (PreH18 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (SeatSpec m n k l d ps flags flags_2 )
.

Definition seat_solve_partial_solve_wit_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z)  (PreH1 : (2 <= m)) (PreH2 : (m <= 1000)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (0 <= k)) (PreH6 : (k < m)) (PreH7 : (0 <= l)) (PreH8 : (l < n)) (PreH9 : (0 <= d)) (PreH10 : (d <= 2000)) (PreH11 : (SeatValidPairs m n d ps )) (PreH12 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.undef_full row (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ (SeatValidPairs m n d ps ) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= k) ”
  &&  “ (k < m) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ (SeatValidPairs m n d ps ) ”
  &&  “ forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2))) ”
  &&  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.undef_full row (m - 1 ) )
  **  (IntArray.undef_full col (n - 1 ) )
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.undef_full vertical (n - 1 ) )
.

Definition seat_solve_partial_solve_wit_2_pure :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z))  (PreH1 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH2 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH3 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH5 : (2 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (0 <= k)) (PreH10 : (k < m)) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2000)) (PreH15 : (SeatValidPairs m n d ps )) (PreH16 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> ((0 <= ((@Znth Z) (t) (rs) (0))) /\ (((@Znth Z) (t) (rs) (0)) <= 2000))) ”
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z))  (PreH1 : (d <= INT_MAX)) (PreH2 : (l <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (d >= INT_MIN)) (PreH7 : (l >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH15 : (2 <= m)) (PreH16 : (m <= 1000)) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (0 <= k)) (PreH20 : (k < m)) (PreH21 : (0 <= l)) (PreH22 : (l < n)) (PreH23 : (0 <= d)) (PreH24 : (d <= 2000)) (PreH25 : (SeatValidPairs m n d ps )) (PreH26 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> ((0 <= ((@Znth Z) (t) (rs) (0))) /\ (((@Znth Z) (t) (rs) (0)) <= 2000))) ”
).

Definition seat_solve_partial_solve_wit_2_pure_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z))  (PreH1 : (d <= INT_MAX)) (PreH2 : (l <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (d >= INT_MIN)) (PreH7 : (l >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH12 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH13 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH15 : (2 <= m)) (PreH16 : (m <= 1000)) (PreH17 : (2 <= n)) (PreH18 : (n <= 1000)) (PreH19 : (0 <= k)) (PreH20 : (k < m)) (PreH21 : (0 <= l)) (PreH22 : (l < n)) (PreH23 : (0 <= d)) (PreH24 : (d <= 2000)) (PreH25 : (SeatValidPairs m n d ps )) (PreH26 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> ((0 <= ((@Znth Z) (t) (rs) (0))) /\ (((@Znth Z) (t) (rs) (0)) <= 2000))) ”
.

Definition seat_solve_partial_solve_wit_2_aux :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z))  (PreH1 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH2 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH3 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH5 : (2 <= m)) (PreH6 : (m <= 1000)) (PreH7 : (2 <= n)) (PreH8 : (n <= 1000)) (PreH9 : (0 <= k)) (PreH10 : (k < m)) (PreH11 : (0 <= l)) (PreH12 : (l < n)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2000)) (PreH15 : (SeatValidPairs m n d ps )) (PreH16 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full col (n - 1 ) cs )
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ (1 <= (m - 1 )) ”
  &&  “ ((m - 1 ) <= 999) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (m - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> ((0 <= ((@Znth Z) (t) (rs) (0))) /\ (((@Znth Z) (t) (rs) (0)) <= 2000))) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d))) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= k) ”
  &&  “ (k < m) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ (SeatValidPairs m n d ps ) ”
  &&  “ forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2))) ”
  &&  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.undef_full horizontal (m - 1 ) )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
  **  (IntArray.undef_full vertical (n - 1 ) )
.

Definition seat_solve_partial_solve_wit_2 := seat_solve_partial_solve_wit_2_pure -> seat_solve_partial_solve_wit_2_aux.

Definition seat_solve_partial_solve_wit_3_pure :=
(
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z))  (PreH1 : (SeatBestCuts rs k flags )) (PreH2 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH3 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH6 : (2 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (0 <= k)) (PreH11 : (k < m)) (PreH12 : (0 <= l)) (PreH13 : (l < n)) (PreH14 : (0 <= d)) (PreH15 : (d <= 2000)) (PreH16 : (SeatValidPairs m n d ps )) (PreH17 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full horizontal (m - 1 ) flags )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> ((0 <= ((@Znth Z) (t) (cs) (0))) /\ (((@Znth Z) (t) (cs) (0)) <= 2000))) ”
) \/
(
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z))  (PreH1 : (d <= INT_MAX)) (PreH2 : (l <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (d >= INT_MIN)) (PreH7 : (l >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (SeatBestCuts rs k flags )) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH16 : (2 <= m)) (PreH17 : (m <= 1000)) (PreH18 : (2 <= n)) (PreH19 : (n <= 1000)) (PreH20 : (0 <= k)) (PreH21 : (k < m)) (PreH22 : (0 <= l)) (PreH23 : (l < n)) (PreH24 : (0 <= d)) (PreH25 : (d <= 2000)) (PreH26 : (SeatValidPairs m n d ps )) (PreH27 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full horizontal (m - 1 ) flags )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> ((0 <= ((@Znth Z) (t) (cs) (0))) /\ (((@Znth Z) (t) (cs) (0)) <= 2000))) ”
).

Definition seat_solve_partial_solve_wit_3_pure_split_goal_1 :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z))  (PreH1 : (d <= INT_MAX)) (PreH2 : (l <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (d >= INT_MIN)) (PreH7 : (l >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (m >= INT_MIN)) (PreH11 : (SeatBestCuts rs k flags )) (PreH12 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH13 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH14 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH15 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH16 : (2 <= m)) (PreH17 : (m <= 1000)) (PreH18 : (2 <= n)) (PreH19 : (n <= 1000)) (PreH20 : (0 <= k)) (PreH21 : (k < m)) (PreH22 : (0 <= l)) (PreH23 : (l < n)) (PreH24 : (0 <= d)) (PreH25 : (d <= 2000)) (PreH26 : (SeatValidPairs m n d ps )) (PreH27 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full horizontal (m - 1 ) flags )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "pairs" ) )) # Ptr  |-> pairs)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "col" ) )) # Ptr  |-> col)
  **  ((( &( "horizontal" ) )) # Ptr  |-> horizontal)
  **  ((( &( "vertical" ) )) # Ptr  |-> vertical)
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> ((0 <= ((@Znth Z) (t) (cs) (0))) /\ (((@Znth Z) (t) (cs) (0)) <= 2000))) ”
.

Definition seat_solve_partial_solve_wit_3_aux :=
forall (ps: (@list Z)) (m: Z) (n: Z) (k: Z) (l: Z) (d: Z) (pairs: Z) (row: Z) (col: Z) (horizontal: Z) (vertical: Z) (rs: (@list Z)) (cs: (@list Z)) (flags: (@list Z))  (PreH1 : (SeatBestCuts rs k flags )) (PreH2 : (((@Zlength Z) (rs)) = (m - 1 ))) (PreH3 : (((@Zlength Z) (cs)) = (n - 1 ))) (PreH4 : forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d)))) (PreH5 : forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d)))) (PreH6 : (2 <= m)) (PreH7 : (m <= 1000)) (PreH8 : (2 <= n)) (PreH9 : (n <= 1000)) (PreH10 : (0 <= k)) (PreH11 : (k < m)) (PreH12 : (0 <= l)) (PreH13 : (l < n)) (PreH14 : (0 <= d)) (PreH15 : (d <= 2000)) (PreH16 : (SeatValidPairs m n d ps )) (PreH17 : forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2)))),
  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full horizontal (m - 1 ) flags )
  **  (IntArray.full pairs (4 * d ) ps )
  **  (IntArray.full col (n - 1 ) cs )
  **  (IntArray.undef_full vertical (n - 1 ) )
|--
  “ (1 <= (n - 1 )) ”
  &&  “ ((n - 1 ) <= 999) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> ((0 <= ((@Znth Z) (t) (cs) (0))) /\ (((@Znth Z) (t) (cs) (0)) <= 2000))) ”
  &&  “ (SeatBestCuts rs k flags ) ”
  &&  “ (((@Zlength Z) (rs)) = (m - 1 )) ”
  &&  “ (((@Zlength Z) (cs)) = (n - 1 )) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (m - 1 ))) -> (((((@Znth Z) (t) (rs) (0)) = (SeatRowCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (rs) (0)))) /\ (((@Znth Z) (t) (rs) (0)) <= d))) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < (n - 1 ))) -> (((((@Znth Z) (t) (cs) (0)) = (SeatColCount (ps) (d) (t))) /\ (0 <= ((@Znth Z) (t) (cs) (0)))) /\ (((@Znth Z) (t) (cs) (0)) <= d))) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= k) ”
  &&  “ (k < m) ”
  &&  “ (0 <= l) ”
  &&  “ (l < n) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 2000) ”
  &&  “ (SeatValidPairs m n d ps ) ”
  &&  “ forall (h1 : (@list Z)), forall (v1 : (@list Z)), forall (h2 : (@list Z)), forall (v2 : (@list Z)), (((SeatSpec m n k l d ps h1 v1 ) /\ (SeatSpec m n k l d ps h2 v2 )) -> ((h1 = h2) /\ (v1 = v2))) ”
  &&  (IntArray.full col (n - 1 ) cs )
  **  (IntArray.undef_full vertical (n - 1 ) )
  **  (IntArray.full row (m - 1 ) rs )
  **  (IntArray.full horizontal (m - 1 ) flags )
  **  (IntArray.full pairs (4 * d ) ps )
.

Definition seat_solve_partial_solve_wit_3 := seat_solve_partial_solve_wit_3_pure -> seat_solve_partial_solve_wit_3_aux.

Module Type VC_Correct.


Axiom proof_of_seat_counts_safety_wit_1 : seat_counts_safety_wit_1.
Axiom proof_of_seat_counts_safety_wit_2 : seat_counts_safety_wit_2.
Axiom proof_of_seat_counts_safety_wit_3 : seat_counts_safety_wit_3.
Axiom proof_of_seat_counts_safety_wit_4 : seat_counts_safety_wit_4.
Axiom proof_of_seat_counts_safety_wit_5 : seat_counts_safety_wit_5.
Axiom proof_of_seat_counts_safety_wit_6 : seat_counts_safety_wit_6.
Axiom proof_of_seat_counts_safety_wit_7 : seat_counts_safety_wit_7.
Axiom proof_of_seat_counts_safety_wit_8 : seat_counts_safety_wit_8.
Axiom proof_of_seat_counts_safety_wit_9 : seat_counts_safety_wit_9.
Axiom proof_of_seat_counts_safety_wit_10 : seat_counts_safety_wit_10.
Axiom proof_of_seat_counts_safety_wit_11 : seat_counts_safety_wit_11.
Axiom proof_of_seat_counts_safety_wit_12 : seat_counts_safety_wit_12.
Axiom proof_of_seat_counts_safety_wit_13 : seat_counts_safety_wit_13.
Axiom proof_of_seat_counts_safety_wit_14 : seat_counts_safety_wit_14.
Axiom proof_of_seat_counts_safety_wit_15 : seat_counts_safety_wit_15.
Axiom proof_of_seat_counts_safety_wit_16 : seat_counts_safety_wit_16.
Axiom proof_of_seat_counts_safety_wit_17 : seat_counts_safety_wit_17.
Axiom proof_of_seat_counts_safety_wit_18 : seat_counts_safety_wit_18.
Axiom proof_of_seat_counts_safety_wit_19 : seat_counts_safety_wit_19.
Axiom proof_of_seat_counts_safety_wit_20 : seat_counts_safety_wit_20.
Axiom proof_of_seat_counts_safety_wit_21 : seat_counts_safety_wit_21.
Axiom proof_of_seat_counts_safety_wit_22 : seat_counts_safety_wit_22.
Axiom proof_of_seat_counts_safety_wit_23 : seat_counts_safety_wit_23.
Axiom proof_of_seat_counts_safety_wit_24 : seat_counts_safety_wit_24.
Axiom proof_of_seat_counts_safety_wit_25 : seat_counts_safety_wit_25.
Axiom proof_of_seat_counts_safety_wit_26 : seat_counts_safety_wit_26.
Axiom proof_of_seat_counts_safety_wit_27 : seat_counts_safety_wit_27.
Axiom proof_of_seat_counts_safety_wit_28 : seat_counts_safety_wit_28.
Axiom proof_of_seat_counts_safety_wit_29 : seat_counts_safety_wit_29.
Axiom proof_of_seat_counts_safety_wit_30 : seat_counts_safety_wit_30.
Axiom proof_of_seat_counts_safety_wit_31 : seat_counts_safety_wit_31.
Axiom proof_of_seat_counts_safety_wit_32 : seat_counts_safety_wit_32.
Axiom proof_of_seat_counts_safety_wit_33 : seat_counts_safety_wit_33.
Axiom proof_of_seat_counts_safety_wit_34 : seat_counts_safety_wit_34.
Axiom proof_of_seat_counts_safety_wit_35 : seat_counts_safety_wit_35.
Axiom proof_of_seat_counts_safety_wit_36 : seat_counts_safety_wit_36.
Axiom proof_of_seat_counts_safety_wit_37 : seat_counts_safety_wit_37.
Axiom proof_of_seat_counts_safety_wit_38 : seat_counts_safety_wit_38.
Axiom proof_of_seat_counts_safety_wit_39 : seat_counts_safety_wit_39.
Axiom proof_of_seat_counts_safety_wit_40 : seat_counts_safety_wit_40.
Axiom proof_of_seat_counts_safety_wit_41 : seat_counts_safety_wit_41.
Axiom proof_of_seat_counts_safety_wit_42 : seat_counts_safety_wit_42.
Axiom proof_of_seat_counts_safety_wit_43 : seat_counts_safety_wit_43.
Axiom proof_of_seat_counts_safety_wit_44 : seat_counts_safety_wit_44.
Axiom proof_of_seat_counts_safety_wit_45 : seat_counts_safety_wit_45.
Axiom proof_of_seat_counts_safety_wit_46 : seat_counts_safety_wit_46.
Axiom proof_of_seat_counts_safety_wit_47 : seat_counts_safety_wit_47.
Axiom proof_of_seat_counts_safety_wit_48 : seat_counts_safety_wit_48.
Axiom proof_of_seat_counts_safety_wit_49 : seat_counts_safety_wit_49.
Axiom proof_of_seat_counts_safety_wit_50 : seat_counts_safety_wit_50.
Axiom proof_of_seat_counts_safety_wit_51 : seat_counts_safety_wit_51.
Axiom proof_of_seat_counts_safety_wit_52 : seat_counts_safety_wit_52.
Axiom proof_of_seat_counts_safety_wit_53 : seat_counts_safety_wit_53.
Axiom proof_of_seat_counts_safety_wit_54 : seat_counts_safety_wit_54.
Axiom proof_of_seat_counts_safety_wit_55 : seat_counts_safety_wit_55.
Axiom proof_of_seat_counts_safety_wit_56 : seat_counts_safety_wit_56.
Axiom proof_of_seat_counts_safety_wit_57 : seat_counts_safety_wit_57.
Axiom proof_of_seat_counts_safety_wit_58 : seat_counts_safety_wit_58.
Axiom proof_of_seat_counts_safety_wit_59 : seat_counts_safety_wit_59.
Axiom proof_of_seat_counts_entail_wit_1 : seat_counts_entail_wit_1.
Axiom proof_of_seat_counts_entail_wit_2 : seat_counts_entail_wit_2.
Axiom proof_of_seat_counts_entail_wit_3 : seat_counts_entail_wit_3.
Axiom proof_of_seat_counts_entail_wit_4 : seat_counts_entail_wit_4.
Axiom proof_of_seat_counts_entail_wit_5 : seat_counts_entail_wit_5.
Axiom proof_of_seat_counts_entail_wit_6 : seat_counts_entail_wit_6.
Axiom proof_of_seat_counts_entail_wit_7_1 : seat_counts_entail_wit_7_1.
Axiom proof_of_seat_counts_entail_wit_7_2 : seat_counts_entail_wit_7_2.
Axiom proof_of_seat_counts_entail_wit_7_3 : seat_counts_entail_wit_7_3.
Axiom proof_of_seat_counts_entail_wit_7_4 : seat_counts_entail_wit_7_4.
Axiom proof_of_seat_counts_return_wit_1 : seat_counts_return_wit_1.
Axiom proof_of_seat_counts_partial_solve_wit_1 : seat_counts_partial_solve_wit_1.
Axiom proof_of_seat_counts_partial_solve_wit_2 : seat_counts_partial_solve_wit_2.
Axiom proof_of_seat_counts_partial_solve_wit_3 : seat_counts_partial_solve_wit_3.
Axiom proof_of_seat_counts_partial_solve_wit_4 : seat_counts_partial_solve_wit_4.
Axiom proof_of_seat_counts_partial_solve_wit_5 : seat_counts_partial_solve_wit_5.
Axiom proof_of_seat_counts_partial_solve_wit_6 : seat_counts_partial_solve_wit_6.
Axiom proof_of_seat_counts_partial_solve_wit_7 : seat_counts_partial_solve_wit_7.
Axiom proof_of_seat_counts_partial_solve_wit_8 : seat_counts_partial_solve_wit_8.
Axiom proof_of_seat_counts_partial_solve_wit_9 : seat_counts_partial_solve_wit_9.
Axiom proof_of_seat_counts_partial_solve_wit_10 : seat_counts_partial_solve_wit_10.
Axiom proof_of_seat_counts_partial_solve_wit_11 : seat_counts_partial_solve_wit_11.
Axiom proof_of_seat_counts_partial_solve_wit_12 : seat_counts_partial_solve_wit_12.
Axiom proof_of_seat_counts_partial_solve_wit_13 : seat_counts_partial_solve_wit_13.
Axiom proof_of_seat_counts_partial_solve_wit_14 : seat_counts_partial_solve_wit_14.
Axiom proof_of_seat_select_safety_wit_1 : seat_select_safety_wit_1.
Axiom proof_of_seat_select_safety_wit_2 : seat_select_safety_wit_2.
Axiom proof_of_seat_select_safety_wit_3 : seat_select_safety_wit_3.
Axiom proof_of_seat_select_safety_wit_4 : seat_select_safety_wit_4.
Axiom proof_of_seat_select_safety_wit_5 : seat_select_safety_wit_5.
Axiom proof_of_seat_select_safety_wit_6 : seat_select_safety_wit_6.
Axiom proof_of_seat_select_safety_wit_7 : seat_select_safety_wit_7.
Axiom proof_of_seat_select_safety_wit_8 : seat_select_safety_wit_8.
Axiom proof_of_seat_select_safety_wit_9 : seat_select_safety_wit_9.
Axiom proof_of_seat_select_safety_wit_10 : seat_select_safety_wit_10.
Axiom proof_of_seat_select_safety_wit_11 : seat_select_safety_wit_11.
Axiom proof_of_seat_select_safety_wit_12 : seat_select_safety_wit_12.
Axiom proof_of_seat_select_safety_wit_13 : seat_select_safety_wit_13.
Axiom proof_of_seat_select_safety_wit_14 : seat_select_safety_wit_14.
Axiom proof_of_seat_select_safety_wit_15 : seat_select_safety_wit_15.
Axiom proof_of_seat_select_safety_wit_16 : seat_select_safety_wit_16.
Axiom proof_of_seat_select_safety_wit_17 : seat_select_safety_wit_17.
Axiom proof_of_seat_select_safety_wit_18 : seat_select_safety_wit_18.
Axiom proof_of_seat_select_safety_wit_19 : seat_select_safety_wit_19.
Axiom proof_of_seat_select_safety_wit_20 : seat_select_safety_wit_20.
Axiom proof_of_seat_select_safety_wit_21 : seat_select_safety_wit_21.
Axiom proof_of_seat_select_entail_wit_1 : seat_select_entail_wit_1.
Axiom proof_of_seat_select_entail_wit_2 : seat_select_entail_wit_2.
Axiom proof_of_seat_select_entail_wit_3_1 : seat_select_entail_wit_3_1.
Axiom proof_of_seat_select_entail_wit_3_2 : seat_select_entail_wit_3_2.
Axiom proof_of_seat_select_entail_wit_3_3 : seat_select_entail_wit_3_3.
Axiom proof_of_seat_select_entail_wit_3_4 : seat_select_entail_wit_3_4.
Axiom proof_of_seat_select_entail_wit_4_1 : seat_select_entail_wit_4_1.
Axiom proof_of_seat_select_entail_wit_4_2 : seat_select_entail_wit_4_2.
Axiom proof_of_seat_select_return_wit_1 : seat_select_return_wit_1.
Axiom proof_of_seat_select_partial_solve_wit_1 : seat_select_partial_solve_wit_1.
Axiom proof_of_seat_select_partial_solve_wit_2 : seat_select_partial_solve_wit_2.
Axiom proof_of_seat_select_partial_solve_wit_3 : seat_select_partial_solve_wit_3.
Axiom proof_of_seat_select_partial_solve_wit_4 : seat_select_partial_solve_wit_4.
Axiom proof_of_seat_select_partial_solve_wit_5 : seat_select_partial_solve_wit_5.
Axiom proof_of_seat_select_partial_solve_wit_6 : seat_select_partial_solve_wit_6.
Axiom proof_of_seat_solve_safety_wit_1 : seat_solve_safety_wit_1.
Axiom proof_of_seat_solve_safety_wit_2 : seat_solve_safety_wit_2.
Axiom proof_of_seat_solve_safety_wit_3 : seat_solve_safety_wit_3.
Axiom proof_of_seat_solve_safety_wit_4 : seat_solve_safety_wit_4.
Axiom proof_of_seat_solve_return_wit_1 : seat_solve_return_wit_1.
Axiom proof_of_seat_solve_partial_solve_wit_1 : seat_solve_partial_solve_wit_1.
Axiom proof_of_seat_solve_partial_solve_wit_2_pure : seat_solve_partial_solve_wit_2_pure.
Axiom proof_of_seat_solve_partial_solve_wit_2 : seat_solve_partial_solve_wit_2.
Axiom proof_of_seat_solve_partial_solve_wit_3_pure : seat_solve_partial_solve_wit_3_pure.
Axiom proof_of_seat_solve_partial_solve_wit_3 : seat_solve_partial_solve_wit_3.

End VC_Correct.
