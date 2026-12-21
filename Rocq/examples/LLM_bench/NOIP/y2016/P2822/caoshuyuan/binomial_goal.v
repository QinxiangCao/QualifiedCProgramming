From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan Require Import binomial_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan Require Import binomial_c_program_spec.
Import binomial_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan.binomial_lib.
Local Open Scope sac_scope.

(*----- Function combination_table -----*)

Definition combination_table_safety_wit_1 :=
forall (initial_table: (@list (@list Z))) (k: Z) (row: Z) (prefix: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= 21)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.undef_full row (2000 + 1 ) )
  **  (IntArray2.full prefix 2001 2001 initial_table )
|--
  “ ((2000 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2000 + 1 )) ”
.

Definition combination_table_safety_wit_2 :=
forall (initial_table: (@list (@list Z))) (k: Z) (row: Z) (prefix: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= 21)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.undef_full row (2000 + 1 ) )
  **  (IntArray2.full prefix 2001 2001 initial_table )
|--
  “ (2000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2000) ”
.

Definition combination_table_safety_wit_3 :=
forall (initial_table: (@list (@list Z))) (k: Z) (row: Z) (prefix: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= 21)),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.undef_full row (2000 + 1 ) )
  **  (IntArray2.full prefix 2001 2001 initial_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_4 :=
forall (initial_table: (@list (@list Z))) (k: Z) (row: Z) (prefix: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= 21)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |-> (2000 + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.undef_full row (2000 + 1 ) )
  **  (IntArray2.full prefix 2001 2001 initial_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition combination_table_safety_wit_5 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (j < width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg row 0 j rs )
  **  (IntArray.undef_seg row j width )
  **  (IntArray2.full prefix width width ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition combination_table_safety_wit_6 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (j < width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray.seg row 0 (j + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (j + 1 ) width )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition combination_table_safety_wit_7 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (j < width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray.seg row 0 (j + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (j + 1 ) width )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition combination_table_safety_wit_8 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (j) (0) ((Znth 0 ps inhabitant)))) (ps)) )
  **  (IntArray.seg row 0 (j + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (j + 1 ) width )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition combination_table_safety_wit_9 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (j) (0) ((Znth 0 ps inhabitant)))) (ps)) )
  **  (IntArray.seg row 0 (j + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (j + 1 ) width )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_10 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (j >= width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg row 0 j rs )
  **  (IntArray.undef_seg row j width )
  **  (IntArray2.full prefix width width ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition combination_table_safety_wit_11 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (j >= width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg row 0 j rs )
  **  (IntArray.undef_seg row j width )
  **  (IntArray2.full prefix width width ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_12 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (j >= width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full row j ((@replace_Znth Z) (0) (1) (rs)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_13 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z) (i: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= 21)) (PreH3 : (width = (2000 + 1 ))) (PreH4 : (j = width)) (PreH5 : (1 <= i)) (PreH6 : (i <= width)) (PreH7 : (0 <= (i * width ))) (PreH8 : ((i * width ) <= (width * width ))) (PreH9 : (RollingBinomialResidues k i width 2000 rs )) (PreH10 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH11 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH12 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (2000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2000) ”
.

Definition combination_table_safety_wit_14 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z) (i: Z)  (PreH1 : (i <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (j = width)) (PreH6 : (1 <= i)) (PreH7 : (i <= width)) (PreH8 : (0 <= (i * width ))) (PreH9 : ((i * width ) <= (width * width ))) (PreH10 : (RollingBinomialResidues k i width 2000 rs )) (PreH11 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH12 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (2000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2000) ”
.

Definition combination_table_safety_wit_15 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= 21)) (PreH3 : (width = (2000 + 1 ))) (PreH4 : (1 <= i)) (PreH5 : (i <= 2000)) (PreH6 : (0 <= j)) (PreH7 : (j <= 2000)) (PreH8 : (0 <= (i * width ))) (PreH9 : ((i * width ) < (width * width ))) (PreH10 : (RollingBinomialResidues k i width j rs )) (PreH11 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH12 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition combination_table_safety_wit_16 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ ((((Znth j rs 0) + (Znth (j - 1 ) rs 0) ) <> (INT_MIN)) \/ (k <> (-1))) ”
  &&  “ (k <> 0) ”
.

Definition combination_table_safety_wit_17 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ (((Znth j rs 0) + (Znth (j - 1 ) rs 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j rs 0) + (Znth (j - 1 ) rs 0) )) ”
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ (((Znth j rs 0) + (Znth (j - 1 ) rs 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j rs 0) + (Znth (j - 1 ) rs 0) )) ”
).

Definition combination_table_safety_wit_17_split_goal_1 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ (((Znth j rs 0) + (Znth (j - 1 ) rs 0) ) <= INT_MAX) ”
.

Definition combination_table_safety_wit_17_split_goal_2 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ ((INT_MIN) <= ((Znth j rs 0) + (Znth (j - 1 ) rs 0) )) ”
.

Definition combination_table_safety_wit_18 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition combination_table_safety_wit_19 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_20 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width ((@replace_Znth Z) (j) ((((Znth j rs 0) + (Znth (j - 1 ) rs 0) ) % ( k ) )) (rs)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition combination_table_safety_wit_21 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width ((@replace_Znth Z) (j) ((((Znth j rs 0) + (Znth (j - 1 ) rs 0) ) % ( k ) )) (rs)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_22 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition combination_table_safety_wit_23 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition combination_table_safety_wit_24 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (0) (0) ((Znth i ps inhabitant)))) (ps)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_25 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= 21)) (PreH3 : (width = (2000 + 1 ))) (PreH4 : (1 <= i)) (PreH5 : (i <= 2000)) (PreH6 : (1 <= j)) (PreH7 : (j <= width)) (PreH8 : (0 <= (i * width ))) (PreH9 : (((i * width ) + width ) <= (width * width ))) (PreH10 : (0 <= ((i * width ) + j ))) (PreH11 : (((i * width ) + j ) <= (width * width ))) (PreH12 : (0 <= (((i - 1 ) * width ) + j ))) (PreH13 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH14 : (0 <= (((i * width ) + j ) - 1 ))) (PreH15 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH16 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH17 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH18 : (RollingBinomialResidues k i width 0 rs )) (PreH19 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH20 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH21 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (2000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2000) ”
.

Definition combination_table_safety_wit_26 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ”
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ”
).

Definition combination_table_safety_wit_26_split_goal_1 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition combination_table_safety_wit_26_split_goal_2 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ ((INT_MIN) <= ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ”
.

Definition combination_table_safety_wit_27 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition combination_table_safety_wit_28 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition combination_table_safety_wit_29 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) )) ”
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) )) ”
).

Definition combination_table_safety_wit_29_split_goal_1 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition combination_table_safety_wit_29_split_goal_2 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ ((INT_MIN) <= (((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) )) ”
.

Definition combination_table_safety_wit_30 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition combination_table_safety_wit_31 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition combination_table_safety_wit_32 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_33 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_34 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_35 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_36 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= i)) (PreH2 : (j <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i <= 2000)) (PreH8 : (1 <= j)) (PreH9 : (j <= width)) (PreH10 : (0 <= (i * width ))) (PreH11 : (((i * width ) + width ) <= (width * width ))) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : (0 <= (((i - 1 ) * width ) + j ))) (PreH15 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH16 : (0 <= (((i * width ) + j ) - 1 ))) (PreH17 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH18 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH19 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH20 : (RollingBinomialResidues k i width 0 rs )) (PreH21 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH22 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition combination_table_safety_wit_37 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 )) ”
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 )) ”
).

Definition combination_table_safety_wit_37_split_goal_1 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 ) <= INT_MAX) ”
.

Definition combination_table_safety_wit_37_split_goal_2 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 )) ”
.

Definition combination_table_safety_wit_38 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_39 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 )) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
  **  ((( &( "count" ) )) # Int  |-> (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition combination_table_safety_wit_40 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 )) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
  **  ((( &( "count" ) )) # Int  |-> (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_41 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j > i)) (PreH2 : (j <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i <= 2000)) (PreH8 : (1 <= j)) (PreH9 : (j <= width)) (PreH10 : (0 <= (i * width ))) (PreH11 : (((i * width ) + width ) <= (width * width ))) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : (0 <= (((i - 1 ) * width ) + j ))) (PreH15 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH16 : (0 <= (((i * width ) + j ) - 1 ))) (PreH17 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH18 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH19 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH20 : (RollingBinomialResidues k i width 0 rs )) (PreH21 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH22 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ((Znth i ps inhabitant)))) (ps)) )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition combination_table_safety_wit_42 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j > i)) (PreH2 : (j <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i <= 2000)) (PreH8 : (1 <= j)) (PreH9 : (j <= width)) (PreH10 : (0 <= (i * width ))) (PreH11 : (((i * width ) + width ) <= (width * width ))) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : (0 <= (((i - 1 ) * width ) + j ))) (PreH15 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH16 : (0 <= (((i * width ) + j ) - 1 ))) (PreH17 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH18 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH19 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH20 : (RollingBinomialResidues k i width 0 rs )) (PreH21 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH22 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ((Znth i ps inhabitant)))) (ps)) )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_43 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) <> 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition combination_table_safety_wit_44 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) <> 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
  **  ((( &( "count" ) )) # Int  |-> ((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_safety_wit_45 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition combination_table_safety_wit_46 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition combination_table_entail_wit_1 :=
(
forall (initial_table: (@list (@list Z))) (k: Z) (row: Z) (prefix: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= 21)),
  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "width" ) )) # Int  |-> (2000 + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  (IntArray.undef_full row (2000 + 1 ) )
  **  (IntArray2.full prefix 2001 2001 initial_table )
|--
  EX (rs: (@list Z))  (ps: (@list (@list Z)))  (width: Z)  (j: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.seg row 0 j rs )
  **  (IntArray.undef_seg row j width )
  **  (IntArray2.full prefix width width ps )
) \/
(
forall (initial_table: (@list (@list Z))) (k: Z) (prefix: Z)  (PreH1 : (2 <= k)) (PreH2 : (k <= 21)),
  (IntArray2.full prefix 2001 2001 initial_table )
|--
  EX (ps: (@list (@list Z))) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2000 + 1 )) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < 0)) -> ((((@Znth Z) (c) ((@nil Z)) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0))) ”
  &&  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) ps )
).

Definition combination_table_entail_wit_2 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (j) (0) ((Znth 0 ps inhabitant)))) (ps)) )
  **  (IntArray.seg row 0 (j + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (j + 1 ) width )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z)))  (width_2: Z)  (j_2: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width_2 = (2000 + 1 )) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= width_2) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < j_2)) -> ((((@Znth Z) (c) (rs_2) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps_2) ((@nil Z)))) (0)) = 0))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.seg row 0 j_2 rs_2 )
  **  (IntArray.undef_seg row j_2 width_2 )
  **  (IntArray2.full prefix width_2 width_2 ps_2 )
) \/
(
forall (k: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))))) = ((j + 1 ) - 0 ))) (PreH2 : (j < width)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= width)) (PreH8 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (0) (((@replace_Znth Z) (j) (0) ((Znth 0 ps inhabitant)))) (ps)) )
|--
  EX (ps_2: (@list (@list Z))) ,
  “ (width = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (2000 + 1 )) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < (j + 1 ))) -> ((((@Znth Z) (c) (((@app Z) (rs) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps_2) ((@nil Z)))) (0)) = 0))) ”
  &&  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) ps_2 )
).

Definition combination_table_entail_wit_3 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (j >= width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  ((( &( "i" ) )) # Int  |-> 1)
  **  (IntArray.full row j ((@replace_Znth Z) (0) (1) (rs)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full prefix width width ps )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z)))  (width_2: Z)  (j_2: Z)  (i: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width_2 = (2000 + 1 )) ”
  &&  “ (j_2 = width_2) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= width_2) ”
  &&  “ (0 <= (i * width_2 )) ”
  &&  “ ((i * width_2 ) <= (width_2 * width_2 )) ”
  &&  “ (RollingBinomialResidues k i width_2 2000 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width_2)) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k width_2 (i * width_2 ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (i * width_2 ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row width_2 rs_2 )
  **  (IntArray2.full prefix width_2 width_2 ps_2 )
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (0) (1) (rs)))) = j)) (PreH2 : (j >= width)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (0 <= j)) (PreH7 : (j <= width)) (PreH8 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray.full row j ((@replace_Znth Z) (0) (1) (rs)) )
  **  (IntArray2.full prefix width width ps )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z))) ,
  “ (j = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (j = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (2000 + 1 )) ”
  &&  “ (0 <= (1 * (2000 + 1 ) )) ”
  &&  “ ((1 * (2000 + 1 ) ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (RollingBinomialResidues k 1 (2000 + 1 ) 2000 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < (2000 + 1 ))) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k (2000 + 1 ) (1 * (2000 + 1 ) ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (1 * (2000 + 1 ) ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) rs_2 )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) ps_2 )
).

Definition combination_table_entail_wit_4 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z) (i: Z)  (PreH1 : (i <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (j = width)) (PreH6 : (1 <= i)) (PreH7 : (i <= width)) (PreH8 : (0 <= (i * width ))) (PreH9 : ((i * width ) <= (width * width ))) (PreH10 : (RollingBinomialResidues k i width 2000 rs )) (PreH11 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH12 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "j" ) )) # Int  |-> 2000)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z)))  (width_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width_2 = (2000 + 1 )) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 <= 2000) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= 2000) ”
  &&  “ (0 <= (i_2 * width_2 )) ”
  &&  “ ((i_2 * width_2 ) < (width_2 * width_2 )) ”
  &&  “ (RollingBinomialResidues k i_2 width_2 j_2 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width_2)) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k width_2 (i_2 * width_2 ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (i_2 * width_2 ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full row width_2 rs_2 )
  **  (IntArray2.full prefix width_2 width_2 ps_2 )
.

Definition combination_table_entail_wit_5 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width ((@replace_Znth Z) (j) ((((Znth j rs 0) + (Znth (j - 1 ) rs 0) ) % ( k ) )) (rs)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j - 1 ))
  **  (IntArray2.full prefix width width ps )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z)))  (width_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width_2 = (2000 + 1 )) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 <= 2000) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= 2000) ”
  &&  “ (0 <= (i_2 * width_2 )) ”
  &&  “ ((i_2 * width_2 ) < (width_2 * width_2 )) ”
  &&  “ (RollingBinomialResidues k i_2 width_2 j_2 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width_2)) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k width_2 (i_2 * width_2 ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (i_2 * width_2 ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full row width_2 rs_2 )
  **  (IntArray2.full prefix width_2 width_2 ps_2 )
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (j) ((((Znth j rs 0) + (Znth (j - 1 ) rs 0) ) % ( k ) )) (rs)))) = width)) (PreH2 : (j > 0)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i <= 2000)) (PreH8 : (0 <= j)) (PreH9 : (j <= 2000)) (PreH10 : (0 <= (i * width ))) (PreH11 : ((i * width ) < (width * width ))) (PreH12 : (RollingBinomialResidues k i width j rs )) (PreH13 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH14 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width ((@replace_Znth Z) (j) ((((Znth j rs 0) + (Znth (j - 1 ) rs 0) ) % ( k ) )) (rs)) )
  **  (IntArray2.full prefix width width ps )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z))) ,
  “ (width = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= 2000) ”
  &&  “ (0 <= (i * (2000 + 1 ) )) ”
  &&  “ ((i * (2000 + 1 ) ) < ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (RollingBinomialResidues k i (2000 + 1 ) (j - 1 ) rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < (2000 + 1 ))) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k (2000 + 1 ) (i * (2000 + 1 ) ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (i * (2000 + 1 ) ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) rs_2 )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) ps_2 )
).

Definition combination_table_entail_wit_6 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (0) (0) ((Znth i ps inhabitant)))) (ps)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> 1)
  **  (IntArray.full row width rs )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z)))  (width_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width_2 = (2000 + 1 )) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 <= 2000) ”
  &&  “ (1 <= j_2) ”
  &&  “ (j_2 <= width_2) ”
  &&  “ (0 <= (i_2 * width_2 )) ”
  &&  “ (((i_2 * width_2 ) + width_2 ) <= (width_2 * width_2 )) ”
  &&  “ (0 <= ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (((i_2 * width_2 ) + j_2 ) <= (width_2 * width_2 )) ”
  &&  “ (0 <= (((i_2 - 1 ) * width_2 ) + j_2 )) ”
  &&  “ ((((i_2 - 1 ) * width_2 ) + j_2 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (0 <= (((i_2 * width_2 ) + j_2 ) - 1 )) ”
  &&  “ ((((i_2 * width_2 ) + j_2 ) - 1 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (0 <= ((((i_2 - 1 ) * width_2 ) + j_2 ) - 1 )) ”
  &&  “ (((((i_2 - 1 ) * width_2 ) + j_2 ) - 1 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (RollingBinomialResidues k i_2 width_2 0 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width_2)) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k width_2 ((i_2 * width_2 ) + j_2 ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i_2 * width_2 ) + j_2 ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full row width_2 rs_2 )
  **  (IntArray2.full prefix width_2 width_2 ps_2 )
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs)) = width)) (PreH2 : (j <= 0)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i <= 2000)) (PreH8 : (0 <= j)) (PreH9 : (j <= 2000)) (PreH10 : (0 <= (i * width ))) (PreH11 : ((i * width ) < (width * width ))) (PreH12 : (RollingBinomialResidues k i width j rs )) (PreH13 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH14 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (0) (0) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z))) ,
  “ (width = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (2000 + 1 )) ”
  &&  “ (0 <= (i * (2000 + 1 ) )) ”
  &&  “ (((i * (2000 + 1 ) ) + (2000 + 1 ) ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (0 <= ((i * (2000 + 1 ) ) + 1 )) ”
  &&  “ (((i * (2000 + 1 ) ) + 1 ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (2000 + 1 ) ) + 1 )) ”
  &&  “ ((((i - 1 ) * (2000 + 1 ) ) + 1 ) < ((i * (2000 + 1 ) ) + 1 )) ”
  &&  “ (0 <= (((i * (2000 + 1 ) ) + 1 ) - 1 )) ”
  &&  “ ((((i * (2000 + 1 ) ) + 1 ) - 1 ) < ((i * (2000 + 1 ) ) + 1 )) ”
  &&  “ (0 <= ((((i - 1 ) * (2000 + 1 ) ) + 1 ) - 1 )) ”
  &&  “ (((((i - 1 ) * (2000 + 1 ) ) + 1 ) - 1 ) < ((i * (2000 + 1 ) ) + 1 )) ”
  &&  “ (RollingBinomialResidues k i (2000 + 1 ) 0 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < (2000 + 1 ))) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k (2000 + 1 ) ((i * (2000 + 1 ) ) + 1 ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * (2000 + 1 ) ) + 1 ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) rs_2 )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) ps_2 )
).

Definition combination_table_entail_wit_7_1 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 )) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z)))  (width_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width_2 = (2000 + 1 )) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 <= 2000) ”
  &&  “ (1 <= j_2) ”
  &&  “ (j_2 <= width_2) ”
  &&  “ (0 <= (i_2 * width_2 )) ”
  &&  “ (((i_2 * width_2 ) + width_2 ) <= (width_2 * width_2 )) ”
  &&  “ (0 <= ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (((i_2 * width_2 ) + j_2 ) <= (width_2 * width_2 )) ”
  &&  “ (0 <= (((i_2 - 1 ) * width_2 ) + j_2 )) ”
  &&  “ ((((i_2 - 1 ) * width_2 ) + j_2 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (0 <= (((i_2 * width_2 ) + j_2 ) - 1 )) ”
  &&  “ ((((i_2 * width_2 ) + j_2 ) - 1 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (0 <= ((((i_2 - 1 ) * width_2 ) + j_2 ) - 1 )) ”
  &&  “ (((((i_2 - 1 ) * width_2 ) + j_2 ) - 1 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (RollingBinomialResidues k i_2 width_2 0 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width_2)) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k width_2 ((i_2 * width_2 ) + j_2 ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i_2 * width_2 ) + j_2 ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full row width_2 rs_2 )
  **  (IntArray2.full prefix width_2 width_2 ps_2 )
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs)) = width)) (PreH2 : ((Znth j rs 0) = 0)) (PreH3 : (j <= i)) (PreH4 : (j <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (width = (2000 + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= 2000)) (PreH10 : (1 <= j)) (PreH11 : (j <= width)) (PreH12 : (0 <= (i * width ))) (PreH13 : (((i * width ) + width ) <= (width * width ))) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : (0 <= (((i - 1 ) * width ) + j ))) (PreH17 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH18 : (0 <= (((i * width ) + j ) - 1 ))) (PreH19 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH20 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH21 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH22 : (RollingBinomialResidues k i width 0 rs )) (PreH23 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH24 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) ) + 1 )) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z))) ,
  “ (width = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (2000 + 1 )) ”
  &&  “ (0 <= (i * (2000 + 1 ) )) ”
  &&  “ (((i * (2000 + 1 ) ) + (2000 + 1 ) ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (0 <= ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (((i * (2000 + 1 ) ) + (j + 1 ) ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) ) < ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (0 <= (((i * (2000 + 1 ) ) + (j + 1 ) ) - 1 )) ”
  &&  “ ((((i * (2000 + 1 ) ) + (j + 1 ) ) - 1 ) < ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (0 <= ((((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) ) - 1 )) ”
  &&  “ (((((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) ) - 1 ) < ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (RollingBinomialResidues k i (2000 + 1 ) 0 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < (2000 + 1 ))) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k (2000 + 1 ) ((i * (2000 + 1 ) ) + (j + 1 ) ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * (2000 + 1 ) ) + (j + 1 ) ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) rs_2 )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) ps_2 )
).

Definition combination_table_entail_wit_7_2 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j > i)) (PreH2 : (j <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i <= 2000)) (PreH8 : (1 <= j)) (PreH9 : (j <= width)) (PreH10 : (0 <= (i * width ))) (PreH11 : (((i * width ) + width ) <= (width * width ))) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : (0 <= (((i - 1 ) * width ) + j ))) (PreH15 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH16 : (0 <= (((i * width ) + j ) - 1 ))) (PreH17 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH18 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH19 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH20 : (RollingBinomialResidues k i width 0 rs )) (PreH21 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH22 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ((Znth i ps inhabitant)))) (ps)) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  (IntArray.full row width rs )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z)))  (width_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width_2 = (2000 + 1 )) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 <= 2000) ”
  &&  “ (1 <= j_2) ”
  &&  “ (j_2 <= width_2) ”
  &&  “ (0 <= (i_2 * width_2 )) ”
  &&  “ (((i_2 * width_2 ) + width_2 ) <= (width_2 * width_2 )) ”
  &&  “ (0 <= ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (((i_2 * width_2 ) + j_2 ) <= (width_2 * width_2 )) ”
  &&  “ (0 <= (((i_2 - 1 ) * width_2 ) + j_2 )) ”
  &&  “ ((((i_2 - 1 ) * width_2 ) + j_2 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (0 <= (((i_2 * width_2 ) + j_2 ) - 1 )) ”
  &&  “ ((((i_2 * width_2 ) + j_2 ) - 1 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (0 <= ((((i_2 - 1 ) * width_2 ) + j_2 ) - 1 )) ”
  &&  “ (((((i_2 - 1 ) * width_2 ) + j_2 ) - 1 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (RollingBinomialResidues k i_2 width_2 0 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width_2)) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k width_2 ((i_2 * width_2 ) + j_2 ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i_2 * width_2 ) + j_2 ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full row width_2 rs_2 )
  **  (IntArray2.full prefix width_2 width_2 ps_2 )
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs)) = width)) (PreH2 : (j > i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z))) ,
  “ (width = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (2000 + 1 )) ”
  &&  “ (0 <= (i * (2000 + 1 ) )) ”
  &&  “ (((i * (2000 + 1 ) ) + (2000 + 1 ) ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (0 <= ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (((i * (2000 + 1 ) ) + (j + 1 ) ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) ) < ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (0 <= (((i * (2000 + 1 ) ) + (j + 1 ) ) - 1 )) ”
  &&  “ ((((i * (2000 + 1 ) ) + (j + 1 ) ) - 1 ) < ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (0 <= ((((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) ) - 1 )) ”
  &&  “ (((((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) ) - 1 ) < ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (RollingBinomialResidues k i (2000 + 1 ) 0 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < (2000 + 1 ))) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k (2000 + 1 ) ((i * (2000 + 1 ) ) + (j + 1 ) ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * (2000 + 1 ) ) + (j + 1 ) ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) rs_2 )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) ps_2 )
).

Definition combination_table_entail_wit_7_3 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) <> 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z)))  (width_2: Z)  (i_2: Z)  (j_2: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width_2 = (2000 + 1 )) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 <= 2000) ”
  &&  “ (1 <= j_2) ”
  &&  “ (j_2 <= width_2) ”
  &&  “ (0 <= (i_2 * width_2 )) ”
  &&  “ (((i_2 * width_2 ) + width_2 ) <= (width_2 * width_2 )) ”
  &&  “ (0 <= ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (((i_2 * width_2 ) + j_2 ) <= (width_2 * width_2 )) ”
  &&  “ (0 <= (((i_2 - 1 ) * width_2 ) + j_2 )) ”
  &&  “ ((((i_2 - 1 ) * width_2 ) + j_2 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (0 <= (((i_2 * width_2 ) + j_2 ) - 1 )) ”
  &&  “ ((((i_2 * width_2 ) + j_2 ) - 1 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (0 <= ((((i_2 - 1 ) * width_2 ) + j_2 ) - 1 )) ”
  &&  “ (((((i_2 - 1 ) * width_2 ) + j_2 ) - 1 ) < ((i_2 * width_2 ) + j_2 )) ”
  &&  “ (RollingBinomialResidues k i_2 width_2 0 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width_2)) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k width_2 ((i_2 * width_2 ) + j_2 ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i_2 * width_2 ) + j_2 ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full row width_2 rs_2 )
  **  (IntArray2.full prefix width_2 width_2 ps_2 )
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (rs)) = width)) (PreH2 : ((Znth j rs 0) <> 0)) (PreH3 : (j <= i)) (PreH4 : (j <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (width = (2000 + 1 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= 2000)) (PreH10 : (1 <= j)) (PreH11 : (j <= width)) (PreH12 : (0 <= (i * width ))) (PreH13 : (((i * width ) + width ) <= (width * width ))) (PreH14 : (0 <= ((i * width ) + j ))) (PreH15 : (((i * width ) + j ) <= (width * width ))) (PreH16 : (0 <= (((i - 1 ) * width ) + j ))) (PreH17 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH18 : (0 <= (((i * width ) + j ) - 1 ))) (PreH19 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH20 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH21 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH22 : (RollingBinomialResidues k i width 0 rs )) (PreH23 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH24 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH25 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) (((((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)) + ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)) ) - ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)) )) ((Znth i ps inhabitant)))) (ps)) )
  **  (IntArray.full row width rs )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z))) ,
  “ (width = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (2000 + 1 )) ”
  &&  “ (0 <= (i * (2000 + 1 ) )) ”
  &&  “ (((i * (2000 + 1 ) ) + (2000 + 1 ) ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (0 <= ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (((i * (2000 + 1 ) ) + (j + 1 ) ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (0 <= (((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ ((((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) ) < ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (0 <= (((i * (2000 + 1 ) ) + (j + 1 ) ) - 1 )) ”
  &&  “ ((((i * (2000 + 1 ) ) + (j + 1 ) ) - 1 ) < ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (0 <= ((((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) ) - 1 )) ”
  &&  “ (((((i - 1 ) * (2000 + 1 ) ) + (j + 1 ) ) - 1 ) < ((i * (2000 + 1 ) ) + (j + 1 ) )) ”
  &&  “ (RollingBinomialResidues k i (2000 + 1 ) 0 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < (2000 + 1 ))) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k (2000 + 1 ) ((i * (2000 + 1 ) ) + (j + 1 ) ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * (2000 + 1 ) ) + (j + 1 ) ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) rs_2 )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) ps_2 )
).

Definition combination_table_entail_wit_8 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z)))  (width_2: Z)  (j_2: Z)  (i_2: Z) ,
  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width_2 = (2000 + 1 )) ”
  &&  “ (j_2 = width_2) ”
  &&  “ (1 <= i_2) ”
  &&  “ (i_2 <= width_2) ”
  &&  “ (0 <= (i_2 * width_2 )) ”
  &&  “ ((i_2 * width_2 ) <= (width_2 * width_2 )) ”
  &&  “ (RollingBinomialResidues k i_2 width_2 2000 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width_2)) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k width_2 (i_2 * width_2 ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (i_2 * width_2 ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "row" ) )) # Ptr  |-> row)
  **  ((( &( "prefix" ) )) # Ptr  |-> prefix)
  **  ((( &( "width" ) )) # Int  |-> width_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full row width_2 rs_2 )
  **  (IntArray2.full prefix width_2 width_2 ps_2 )
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (rs)) = width)) (PreH2 : (j > 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i <= 2000)) (PreH8 : (1 <= j)) (PreH9 : (j <= width)) (PreH10 : (0 <= (i * width ))) (PreH11 : (((i * width ) + width ) <= (width * width ))) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : (0 <= (((i - 1 ) * width ) + j ))) (PreH15 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH16 : (0 <= (((i * width ) + j ) - 1 ))) (PreH17 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH18 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH19 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH20 : (RollingBinomialResidues k i width 0 rs )) (PreH21 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH22 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  EX (rs_2: (@list Z))  (ps_2: (@list (@list Z))) ,
  “ (j = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (j = (2000 + 1 )) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (2000 + 1 )) ”
  &&  “ (0 <= ((i + 1 ) * (2000 + 1 ) )) ”
  &&  “ (((i + 1 ) * (2000 + 1 ) ) <= ((2000 + 1 ) * (2000 + 1 ) )) ”
  &&  “ (RollingBinomialResidues k (i + 1 ) (2000 + 1 ) 2000 rs_2 ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < (2000 + 1 ))) -> ((0 <= ((@Znth Z) (c) (rs_2) (0))) /\ (((@Znth Z) (c) (rs_2) (0)) < k))) ”
  &&  “ (BinomialPrefix k (2000 + 1 ) ((i + 1 ) * (2000 + 1 ) ) ((@concat Z) (ps_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i + 1 ) * (2000 + 1 ) ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps_2))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps_2))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) rs_2 )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) ps_2 )
).

Definition combination_table_return_wit_1 :=
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z) (i: Z)  (PreH1 : (i > 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (j = width)) (PreH6 : (1 <= i)) (PreH7 : (i <= width)) (PreH8 : (0 <= (i * width ))) (PreH9 : ((i * width ) <= (width * width ))) (PreH10 : (RollingBinomialResidues k i width 2000 rs )) (PreH11 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH12 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  EX (r: (@list Z))  (table: (@list (@list Z))) ,
  “ (BinomialTable k 2000 table ) ”
  &&  “ forall (a : Z), forall (b : Z), (((((0 <= a) /\ (a <= 2000)) /\ (0 <= b)) /\ (b <= 2000)) -> ((0 <= ((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0))) /\ (((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) r )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) table )
) \/
(
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z) (i: Z)  (PreH1 : (i > 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (j = width)) (PreH6 : (1 <= i)) (PreH7 : (i <= width)) (PreH8 : (0 <= (i * width ))) (PreH9 : ((i * width ) <= (width * width ))) (PreH10 : (RollingBinomialResidues k i width 2000 rs )) (PreH11 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH12 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  EX (r: (@list Z))  (table: (@list (@list Z))) ,
  “ (BinomialTable k 2000 table ) ”
  &&  “ forall (a : Z), forall (b : Z), (((((0 <= a) /\ (a <= 2000)) /\ (0 <= b)) /\ (b <= 2000)) -> ((0 <= ((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0))) /\ (((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0)) <= 4004001))) ”
  &&  (IntArray.full row (2000 + 1 ) r )
  **  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) table )
).

Definition combination_table_partial_solve_wit_1 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (j < width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray.seg row 0 j rs )
  **  (IntArray.undef_seg row j width )
  **  (IntArray2.full prefix width width ps )
|--
  “ (j < width) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0))) ”
  &&  (((row + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg row (j + 1 ) width )
  **  (IntArray.seg row 0 j rs )
  **  (IntArray2.full prefix width width ps )
.

Definition combination_table_partial_solve_wit_2 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray.seg row 0 (j + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (j + 1 ) width )
  **  (IntArray2.full prefix width width ps )
|--
  “ (j < width) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0))) ”
  &&  ((((prefix + (0 * (2001 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (prefix + (0 * (2001 * sizeof(INT)))) j 0 width (Znth 0 ps inhabitant) )
  **  (IntArray2.missing_i prefix 0 0 width width ps )
  **  (IntArray.seg row 0 (j + 1 ) ((@app Z) (rs) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg row (j + 1 ) width )
.

Definition combination_table_partial_solve_wit_3 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (j: Z)  (PreH1 : (j >= width)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (0 <= j)) (PreH6 : (j <= width)) (PreH7 : forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0)))),
  (IntArray.seg row 0 j rs )
  **  (IntArray.undef_seg row j width )
  **  (IntArray2.full prefix width width ps )
|--
  “ (j >= width) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= width) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < j)) -> ((((@Znth Z) (c) (rs) (0)) = 0) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (0) (ps) ((@nil Z)))) (0)) = 0))) ”
  &&  (((row + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i row 0 0 j rs )
  **  (IntArray2.full prefix width width ps )
.

Definition combination_table_partial_solve_wit_4 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (j > 0) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 2000) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ ((i * width ) < (width * width )) ”
  &&  “ (RollingBinomialResidues k i width j rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  (((row + (j * sizeof(INT)))) # Int  |-> (Znth j rs 0))
  **  (IntArray.missing_i row j 0 width rs )
  **  (IntArray2.full prefix width width ps )
.

Definition combination_table_partial_solve_wit_5 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (j > 0) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 2000) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ ((i * width ) < (width * width )) ”
  &&  “ (RollingBinomialResidues k i width j rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  (((row + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) rs 0))
  **  (IntArray.missing_i row (j - 1 ) 0 width rs )
  **  (IntArray2.full prefix width width ps )
.

Definition combination_table_partial_solve_wit_6 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j > 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (j > 0) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 2000) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ ((i * width ) < (width * width )) ”
  &&  “ (RollingBinomialResidues k i width j rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  (((row + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i row j 0 width rs )
  **  (IntArray2.full prefix width width ps )
.

Definition combination_table_partial_solve_wit_7 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 0)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (0 <= j)) (PreH8 : (j <= 2000)) (PreH9 : (0 <= (i * width ))) (PreH10 : ((i * width ) < (width * width ))) (PreH11 : (RollingBinomialResidues k i width j rs )) (PreH12 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH13 : (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (j <= 0) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= 2000) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ ((i * width ) < (width * width )) ”
  &&  “ (RollingBinomialResidues k i width j rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width (i * width ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (i * width ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  ((((prefix + (i * (2001 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (prefix + (i * (2001 * sizeof(INT)))) 0 0 width (Znth i ps inhabitant) )
  **  (IntArray2.missing_i prefix i 0 width width ps )
  **  (IntArray.full row width rs )
.

Definition combination_table_partial_solve_wit_8 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ (j <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ (((i * width ) + width ) <= (width * width )) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (0 <= (((i * width ) + j ) - 1 )) ”
  &&  “ ((((i * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (0 <= ((((i - 1 ) * width ) + j ) - 1 )) ”
  &&  “ (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (RollingBinomialResidues k i width 0 rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  ((((prefix + ((i - 1 ) * (2001 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth (i - 1 ) ps inhabitant)) (0)))
  **  (IntArray.missing_i (prefix + ((i - 1 ) * (2001 * sizeof(INT)))) j 0 width (Znth (i - 1 ) ps inhabitant) )
  **  (IntArray2.missing_i prefix (i - 1 ) 0 width width ps )
  **  (IntArray.full row width rs )
.

Definition combination_table_partial_solve_wit_9 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  (IntArray.full row width rs )
|--
  “ (j <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ (((i * width ) + width ) <= (width * width )) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (0 <= (((i * width ) + j ) - 1 )) ”
  &&  “ ((((i * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (0 <= ((((i - 1 ) * width ) + j ) - 1 )) ”
  &&  “ (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (RollingBinomialResidues k i width 0 rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  ((((prefix + (i * (2001 * sizeof(INT)))) + ((j - 1 ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((j - 1 )) ((Znth i ps inhabitant)) (0)))
  **  (IntArray.missing_i (prefix + (i * (2001 * sizeof(INT)))) (j - 1 ) 0 width (Znth i ps inhabitant) )
  **  (IntArray2.missing_i prefix i 0 width width ps )
  **  (IntArray.full row width rs )
.

Definition combination_table_partial_solve_wit_10 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j <= 2000)) (PreH2 : (2 <= k)) (PreH3 : (k <= 21)) (PreH4 : (width = (2000 + 1 ))) (PreH5 : (1 <= i)) (PreH6 : (i <= 2000)) (PreH7 : (1 <= j)) (PreH8 : (j <= width)) (PreH9 : (0 <= (i * width ))) (PreH10 : (((i * width ) + width ) <= (width * width ))) (PreH11 : (0 <= ((i * width ) + j ))) (PreH12 : (((i * width ) + j ) <= (width * width ))) (PreH13 : (0 <= (((i - 1 ) * width ) + j ))) (PreH14 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH15 : (0 <= (((i * width ) + j ) - 1 ))) (PreH16 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH17 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH18 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (RollingBinomialResidues k i width 0 rs )) (PreH20 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH21 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH22 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  (IntArray.full row width rs )
|--
  “ (j <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ (((i * width ) + width ) <= (width * width )) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (0 <= (((i * width ) + j ) - 1 )) ”
  &&  “ ((((i * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (0 <= ((((i - 1 ) * width ) + j ) - 1 )) ”
  &&  “ (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (RollingBinomialResidues k i width 0 rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  ((((prefix + ((i - 1 ) * (2001 * sizeof(INT)))) + ((j - 1 ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((j - 1 )) ((Znth (i - 1 ) ps inhabitant)) (0)))
  **  (IntArray.missing_i (prefix + ((i - 1 ) * (2001 * sizeof(INT)))) (j - 1 ) 0 width (Znth (i - 1 ) ps inhabitant) )
  **  (IntArray2.missing_i prefix (i - 1 ) 0 width width ps )
  **  (IntArray.full row width rs )
.

Definition combination_table_partial_solve_wit_11 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  (PreH1 : (j <= i)) (PreH2 : (j <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i <= 2000)) (PreH8 : (1 <= j)) (PreH9 : (j <= width)) (PreH10 : (0 <= (i * width ))) (PreH11 : (((i * width ) + width ) <= (width * width ))) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : (0 <= (((i - 1 ) * width ) + j ))) (PreH15 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH16 : (0 <= (((i * width ) + j ) - 1 ))) (PreH17 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH18 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH19 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH20 : (RollingBinomialResidues k i width 0 rs )) (PreH21 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH22 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  (IntArray.full row width rs )
|--
  “ (j <= i) ”
  &&  “ (j <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ (((i * width ) + width ) <= (width * width )) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (0 <= (((i * width ) + j ) - 1 )) ”
  &&  “ ((((i * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (0 <= ((((i - 1 ) * width ) + j ) - 1 )) ”
  &&  “ (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (RollingBinomialResidues k i width 0 rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  (((row + (j * sizeof(INT)))) # Int  |-> (Znth j rs 0))
  **  (IntArray.missing_i row j 0 width rs )
  **  (IntArray2.full prefix width width ps )
.

Definition combination_table_partial_solve_wit_12 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) = 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ ((Znth j rs 0) = 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ (((i * width ) + width ) <= (width * width )) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (0 <= (((i * width ) + j ) - 1 )) ”
  &&  “ ((((i * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (0 <= ((((i - 1 ) * width ) + j ) - 1 )) ”
  &&  “ (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (RollingBinomialResidues k i width 0 rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  ((((prefix + (i * (2001 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (prefix + (i * (2001 * sizeof(INT)))) j 0 width (Znth i ps inhabitant) )
  **  (IntArray2.missing_i prefix i 0 width width ps )
  **  (IntArray.full row width rs )
.

Definition combination_table_partial_solve_wit_13 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j > i)) (PreH2 : (j <= 2000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 21)) (PreH5 : (width = (2000 + 1 ))) (PreH6 : (1 <= i)) (PreH7 : (i <= 2000)) (PreH8 : (1 <= j)) (PreH9 : (j <= width)) (PreH10 : (0 <= (i * width ))) (PreH11 : (((i * width ) + width ) <= (width * width ))) (PreH12 : (0 <= ((i * width ) + j ))) (PreH13 : (((i * width ) + j ) <= (width * width ))) (PreH14 : (0 <= (((i - 1 ) * width ) + j ))) (PreH15 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH16 : (0 <= (((i * width ) + j ) - 1 ))) (PreH17 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH18 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH19 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH20 : (RollingBinomialResidues k i width 0 rs )) (PreH21 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH22 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH23 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray2.full prefix width width ps )
  **  (IntArray.full row width rs )
|--
  “ (j > i) ”
  &&  “ (j <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ (((i * width ) + width ) <= (width * width )) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (0 <= (((i * width ) + j ) - 1 )) ”
  &&  “ ((((i * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (0 <= ((((i - 1 ) * width ) + j ) - 1 )) ”
  &&  “ (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (RollingBinomialResidues k i width 0 rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  ((((prefix + (i * (2001 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (prefix + (i * (2001 * sizeof(INT)))) j 0 width (Znth i ps inhabitant) )
  **  (IntArray2.missing_i prefix i 0 width width ps )
  **  (IntArray.full row width rs )
.

Definition combination_table_partial_solve_wit_14 :=
forall (k: Z) (row: Z) (prefix: Z) (rs: (@list Z)) (ps: (@list (@list Z))) (width: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth j rs 0) <> 0)) (PreH2 : (j <= i)) (PreH3 : (j <= 2000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 21)) (PreH6 : (width = (2000 + 1 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= 2000)) (PreH9 : (1 <= j)) (PreH10 : (j <= width)) (PreH11 : (0 <= (i * width ))) (PreH12 : (((i * width ) + width ) <= (width * width ))) (PreH13 : (0 <= ((i * width ) + j ))) (PreH14 : (((i * width ) + j ) <= (width * width ))) (PreH15 : (0 <= (((i - 1 ) * width ) + j ))) (PreH16 : ((((i - 1 ) * width ) + j ) < ((i * width ) + j ))) (PreH17 : (0 <= (((i * width ) + j ) - 1 ))) (PreH18 : ((((i * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH19 : (0 <= ((((i - 1 ) * width ) + j ) - 1 ))) (PreH20 : (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j ))) (PreH21 : (RollingBinomialResidues k i width 0 rs )) (PreH22 : forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k)))) (PreH23 : (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) )) (PreH24 : forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001)))),
  (IntArray.full row width rs )
  **  (IntArray2.full prefix width width ps )
|--
  “ ((Znth j rs 0) <> 0) ”
  &&  “ (j <= i) ”
  &&  “ (j <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (width = (2000 + 1 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= 2000) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= width) ”
  &&  “ (0 <= (i * width )) ”
  &&  “ (((i * width ) + width ) <= (width * width )) ”
  &&  “ (0 <= ((i * width ) + j )) ”
  &&  “ (((i * width ) + j ) <= (width * width )) ”
  &&  “ (0 <= (((i - 1 ) * width ) + j )) ”
  &&  “ ((((i - 1 ) * width ) + j ) < ((i * width ) + j )) ”
  &&  “ (0 <= (((i * width ) + j ) - 1 )) ”
  &&  “ ((((i * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (0 <= ((((i - 1 ) * width ) + j ) - 1 )) ”
  &&  “ (((((i - 1 ) * width ) + j ) - 1 ) < ((i * width ) + j )) ”
  &&  “ (RollingBinomialResidues k i width 0 rs ) ”
  &&  “ forall (c : Z), (((0 <= c) /\ (c < width)) -> ((0 <= ((@Znth Z) (c) (rs) (0))) /\ (((@Znth Z) (c) (rs) (0)) < k))) ”
  &&  “ (BinomialPrefix k width ((i * width ) + j ) ((@concat Z) (ps)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((i * width ) + j ))) -> ((0 <= ((@Znth Z) (p) (((@concat Z) (ps))) (0))) /\ (((@Znth Z) (p) (((@concat Z) (ps))) (0)) <= 4004001))) ”
  &&  ((((prefix + (i * (2001 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (prefix + (i * (2001 * sizeof(INT)))) j 0 width (Znth i ps inhabitant) )
  **  (IntArray2.missing_i prefix i 0 width width ps )
  **  (IntArray.full row width rs )
.

(*----- Function combination_query -----*)

Definition combination_query_return_wit_1 :=
(
forall (k: Z) (table: (@list (@list Z))) (n: Z) (m: Z) (prefix: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= n)) (PreH2 : (n <= 2000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (BinomialTable k 2000 table )) (PreH8 : forall (a : Z), forall (b : Z), (((((0 <= a) /\ (a <= 2000)) /\ (0 <= b)) /\ (b <= 2000)) -> ((0 <= ((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0))) /\ (((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0)) <= 4004001)))),
  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) table )
|--
  “ (((@Znth Z) (m) ((Znth n table inhabitant)) (0)) = (BinomialDivisibleCount (k) (n) (m))) ”
  &&  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) table )
) \/
(
forall (k: Z) (table: (@list (@list Z))) (n: Z) (m: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= n)) (PreH2 : (n <= 2000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (BinomialTable k 2000 table )) (PreH8 : forall (a : Z), forall (b : Z), (((((0 <= a) /\ (a <= 2000)) /\ (0 <= b)) /\ (b <= 2000)) -> ((0 <= ((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0))) /\ (((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0)) <= 4004001)))),
  TT && emp 
|--
  “ (((@Znth Z) (m) ((Znth n table inhabitant)) (0)) = (BinomialDivisibleCount (k) (n) (m))) ”
  &&  emp
).

Definition combination_query_return_wit_1_split_goal_1 :=
forall (k: Z) (table: (@list (@list Z))) (n: Z) (m: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= n)) (PreH2 : (n <= 2000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (BinomialTable k 2000 table )) (PreH8 : forall (a : Z), forall (b : Z), (((((0 <= a) /\ (a <= 2000)) /\ (0 <= b)) /\ (b <= 2000)) -> ((0 <= ((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0))) /\ (((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0)) <= 4004001)))),
  (((@Znth Z) (m) ((Znth n table inhabitant)) (0)) = (BinomialDivisibleCount (k) (n) (m)))
.

Definition combination_query_partial_solve_wit_1 :=
forall (k: Z) (table: (@list (@list Z))) (n: Z) (m: Z) (prefix: Z)  `(Inhabited (@list Z)) (PreH1 : (0 <= n)) (PreH2 : (n <= 2000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 21)) (PreH7 : (BinomialTable k 2000 table )) (PreH8 : forall (a : Z), forall (b : Z), (((((0 <= a) /\ (a <= 2000)) /\ (0 <= b)) /\ (b <= 2000)) -> ((0 <= ((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0))) /\ (((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0)) <= 4004001)))),
  (IntArray2.full prefix (2000 + 1 ) (2000 + 1 ) table )
|--
  “ (0 <= n) ”
  &&  “ (n <= 2000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 21) ”
  &&  “ (BinomialTable k 2000 table ) ”
  &&  “ forall (a : Z), forall (b : Z), (((((0 <= a) /\ (a <= 2000)) /\ (0 <= b)) /\ (b <= 2000)) -> ((0 <= ((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0))) /\ (((@Znth Z) (b) (((@Znth (@list Z)) (a) (table) ((@nil Z)))) (0)) <= 4004001))) ”
  &&  ((((prefix + (n * (2001 * sizeof(INT)))) + (m * sizeof(INT)))) # Int  |-> ((@Znth Z) (m) ((Znth n table inhabitant)) (0)))
  **  (IntArray.missing_i (prefix + (n * (2001 * sizeof(INT)))) m 0 (2000 + 1 ) (Znth n table inhabitant) )
  **  (IntArray2.missing_i prefix n 0 (2000 + 1 ) (2000 + 1 ) table )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_combination_table_safety_wit_1 : combination_table_safety_wit_1.
Axiom proof_of_combination_table_safety_wit_2 : combination_table_safety_wit_2.
Axiom proof_of_combination_table_safety_wit_3 : combination_table_safety_wit_3.
Axiom proof_of_combination_table_safety_wit_4 : combination_table_safety_wit_4.
Axiom proof_of_combination_table_safety_wit_5 : combination_table_safety_wit_5.
Axiom proof_of_combination_table_safety_wit_6 : combination_table_safety_wit_6.
Axiom proof_of_combination_table_safety_wit_7 : combination_table_safety_wit_7.
Axiom proof_of_combination_table_safety_wit_8 : combination_table_safety_wit_8.
Axiom proof_of_combination_table_safety_wit_9 : combination_table_safety_wit_9.
Axiom proof_of_combination_table_safety_wit_10 : combination_table_safety_wit_10.
Axiom proof_of_combination_table_safety_wit_11 : combination_table_safety_wit_11.
Axiom proof_of_combination_table_safety_wit_12 : combination_table_safety_wit_12.
Axiom proof_of_combination_table_safety_wit_13 : combination_table_safety_wit_13.
Axiom proof_of_combination_table_safety_wit_14 : combination_table_safety_wit_14.
Axiom proof_of_combination_table_safety_wit_15 : combination_table_safety_wit_15.
Axiom proof_of_combination_table_safety_wit_16 : combination_table_safety_wit_16.
Axiom proof_of_combination_table_safety_wit_17 : combination_table_safety_wit_17.
Axiom proof_of_combination_table_safety_wit_18 : combination_table_safety_wit_18.
Axiom proof_of_combination_table_safety_wit_19 : combination_table_safety_wit_19.
Axiom proof_of_combination_table_safety_wit_20 : combination_table_safety_wit_20.
Axiom proof_of_combination_table_safety_wit_21 : combination_table_safety_wit_21.
Axiom proof_of_combination_table_safety_wit_22 : combination_table_safety_wit_22.
Axiom proof_of_combination_table_safety_wit_23 : combination_table_safety_wit_23.
Axiom proof_of_combination_table_safety_wit_24 : combination_table_safety_wit_24.
Axiom proof_of_combination_table_safety_wit_25 : combination_table_safety_wit_25.
Axiom proof_of_combination_table_safety_wit_26 : combination_table_safety_wit_26.
Axiom proof_of_combination_table_safety_wit_27 : combination_table_safety_wit_27.
Axiom proof_of_combination_table_safety_wit_28 : combination_table_safety_wit_28.
Axiom proof_of_combination_table_safety_wit_29 : combination_table_safety_wit_29.
Axiom proof_of_combination_table_safety_wit_30 : combination_table_safety_wit_30.
Axiom proof_of_combination_table_safety_wit_31 : combination_table_safety_wit_31.
Axiom proof_of_combination_table_safety_wit_32 : combination_table_safety_wit_32.
Axiom proof_of_combination_table_safety_wit_33 : combination_table_safety_wit_33.
Axiom proof_of_combination_table_safety_wit_34 : combination_table_safety_wit_34.
Axiom proof_of_combination_table_safety_wit_35 : combination_table_safety_wit_35.
Axiom proof_of_combination_table_safety_wit_36 : combination_table_safety_wit_36.
Axiom proof_of_combination_table_safety_wit_37 : combination_table_safety_wit_37.
Axiom proof_of_combination_table_safety_wit_38 : combination_table_safety_wit_38.
Axiom proof_of_combination_table_safety_wit_39 : combination_table_safety_wit_39.
Axiom proof_of_combination_table_safety_wit_40 : combination_table_safety_wit_40.
Axiom proof_of_combination_table_safety_wit_41 : combination_table_safety_wit_41.
Axiom proof_of_combination_table_safety_wit_42 : combination_table_safety_wit_42.
Axiom proof_of_combination_table_safety_wit_43 : combination_table_safety_wit_43.
Axiom proof_of_combination_table_safety_wit_44 : combination_table_safety_wit_44.
Axiom proof_of_combination_table_safety_wit_45 : combination_table_safety_wit_45.
Axiom proof_of_combination_table_safety_wit_46 : combination_table_safety_wit_46.
Axiom proof_of_combination_table_entail_wit_1 : combination_table_entail_wit_1.
Axiom proof_of_combination_table_entail_wit_2 : combination_table_entail_wit_2.
Axiom proof_of_combination_table_entail_wit_3 : combination_table_entail_wit_3.
Axiom proof_of_combination_table_entail_wit_4 : combination_table_entail_wit_4.
Axiom proof_of_combination_table_entail_wit_5 : combination_table_entail_wit_5.
Axiom proof_of_combination_table_entail_wit_6 : combination_table_entail_wit_6.
Axiom proof_of_combination_table_entail_wit_7_1 : combination_table_entail_wit_7_1.
Axiom proof_of_combination_table_entail_wit_7_2 : combination_table_entail_wit_7_2.
Axiom proof_of_combination_table_entail_wit_7_3 : combination_table_entail_wit_7_3.
Axiom proof_of_combination_table_entail_wit_8 : combination_table_entail_wit_8.
Axiom proof_of_combination_table_return_wit_1 : combination_table_return_wit_1.
Axiom proof_of_combination_table_partial_solve_wit_1 : combination_table_partial_solve_wit_1.
Axiom proof_of_combination_table_partial_solve_wit_2 : combination_table_partial_solve_wit_2.
Axiom proof_of_combination_table_partial_solve_wit_3 : combination_table_partial_solve_wit_3.
Axiom proof_of_combination_table_partial_solve_wit_4 : combination_table_partial_solve_wit_4.
Axiom proof_of_combination_table_partial_solve_wit_5 : combination_table_partial_solve_wit_5.
Axiom proof_of_combination_table_partial_solve_wit_6 : combination_table_partial_solve_wit_6.
Axiom proof_of_combination_table_partial_solve_wit_7 : combination_table_partial_solve_wit_7.
Axiom proof_of_combination_table_partial_solve_wit_8 : combination_table_partial_solve_wit_8.
Axiom proof_of_combination_table_partial_solve_wit_9 : combination_table_partial_solve_wit_9.
Axiom proof_of_combination_table_partial_solve_wit_10 : combination_table_partial_solve_wit_10.
Axiom proof_of_combination_table_partial_solve_wit_11 : combination_table_partial_solve_wit_11.
Axiom proof_of_combination_table_partial_solve_wit_12 : combination_table_partial_solve_wit_12.
Axiom proof_of_combination_table_partial_solve_wit_13 : combination_table_partial_solve_wit_13.
Axiom proof_of_combination_table_partial_solve_wit_14 : combination_table_partial_solve_wit_14.
Axiom proof_of_combination_query_return_wit_1 : combination_query_return_wit_1.
Axiom proof_of_combination_query_partial_solve_wit_1 : combination_query_partial_solve_wit_1.

End VC_Correct.
