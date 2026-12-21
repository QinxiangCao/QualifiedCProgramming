From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2038 Require Import wireless_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2038 Require Import wireless_c_program_spec.
Import wireless_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2038.wireless_lib.
Local Open Scope sac_scope.

(*----- Function wireless_score -----*)

Definition wireless_score_safety_wit_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20)) (PreH3 : (1 <= d)) (PreH4 : (d <= 20)) (PreH5 : (WirelessPre lx ly lw n d )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH9 : (0 <= x)) (PreH10 : (x <= 128)) (PreH11 : (0 <= y)) (PreH12 : (y <= 128)),
  ((( &( "score" ) )) # Int  |->_)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition wireless_score_safety_wit_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20)) (PreH3 : (1 <= d)) (PreH4 : (d <= 20)) (PreH5 : (WirelessPre lx ly lw n d )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH9 : (0 <= x)) (PreH10 : (x <= 128)) (PreH11 : (0 <= y)) (PreH12 : (y <= 128)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Int  |-> 0)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition wireless_score_safety_wit_3 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 128)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= score)) (PreH17 : (score <= (i * 1000000 ))) (PreH18 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ ((x - d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x - d )) ”
.

Definition wireless_score_safety_wit_4 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((x - d ) <= (Znth i lx 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : (1 <= d)) (PreH6 : (d <= 20)) (PreH7 : (WirelessPre lx ly lw n d )) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH11 : (0 <= x)) (PreH12 : (x <= 128)) (PreH13 : (0 <= y)) (PreH14 : (y <= 128)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= score)) (PreH18 : (score <= (i * 1000000 ))) (PreH19 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ ((x + d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + d )) ”
.

Definition wireless_score_safety_wit_5 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i lx 0) <= (x + d ))) (PreH2 : ((x - d ) <= (Znth i lx 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= score)) (PreH19 : (score <= (i * 1000000 ))) (PreH20 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ ((y - d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y - d )) ”
.

Definition wireless_score_safety_wit_6 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((y - d ) <= (Znth i ly 0))) (PreH2 : ((Znth i lx 0) <= (x + d ))) (PreH3 : ((x - d ) <= (Znth i lx 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 20)) (PreH7 : (1 <= d)) (PreH8 : (d <= 20)) (PreH9 : (WirelessPre lx ly lw n d )) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH13 : (0 <= x)) (PreH14 : (x <= 128)) (PreH15 : (0 <= y)) (PreH16 : (y <= 128)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= score)) (PreH20 : (score <= (i * 1000000 ))) (PreH21 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ ((y + d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y + d )) ”
.

Definition wireless_score_safety_wit_7 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) <= (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full weight n lw )
  **  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((score + (Znth i lw 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (score + (Znth i lw 0) )) ”
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) <= (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full weight n lw )
  **  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((score + (Znth i lw 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (score + (Znth i lw 0) )) ”
).

Definition wireless_score_safety_wit_7_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) <= (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full weight n lw )
  **  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((score + (Znth i lw 0) ) <= INT_MAX) ”
.

Definition wireless_score_safety_wit_7_split_goal_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) <= (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full weight n lw )
  **  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
|--
  “ ((INT_MIN) <= (score + (Znth i lw 0) )) ”
.

Definition wireless_score_safety_wit_8 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) <= (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full weight n lw )
  **  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> (score + (Znth i lw 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition wireless_score_safety_wit_9 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) <= (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full weight n lw )
  **  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> (score + (Znth i lw 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_score_safety_wit_10 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((y - d ) > (Znth i ly 0))) (PreH2 : ((Znth i lx 0) <= (x + d ))) (PreH3 : ((x - d ) <= (Znth i lx 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 20)) (PreH7 : (1 <= d)) (PreH8 : (d <= 20)) (PreH9 : (WirelessPre lx ly lw n d )) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH13 : (0 <= x)) (PreH14 : (x <= 128)) (PreH15 : (0 <= y)) (PreH16 : (y <= 128)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= score)) (PreH20 : (score <= (i * 1000000 ))) (PreH21 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition wireless_score_safety_wit_11 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((y - d ) > (Znth i ly 0))) (PreH2 : ((Znth i lx 0) <= (x + d ))) (PreH3 : ((x - d ) <= (Znth i lx 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 20)) (PreH7 : (1 <= d)) (PreH8 : (d <= 20)) (PreH9 : (WirelessPre lx ly lw n d )) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH13 : (0 <= x)) (PreH14 : (x <= 128)) (PreH15 : (0 <= y)) (PreH16 : (y <= 128)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= score)) (PreH20 : (score <= (i * 1000000 ))) (PreH21 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_score_safety_wit_12 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((x - d ) > (Znth i lx 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : (1 <= d)) (PreH6 : (d <= 20)) (PreH7 : (WirelessPre lx ly lw n d )) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH11 : (0 <= x)) (PreH12 : (x <= 128)) (PreH13 : (0 <= y)) (PreH14 : (y <= 128)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= score)) (PreH18 : (score <= (i * 1000000 ))) (PreH19 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition wireless_score_safety_wit_13 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((x - d ) > (Znth i lx 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : (1 <= d)) (PreH6 : (d <= 20)) (PreH7 : (WirelessPre lx ly lw n d )) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH11 : (0 <= x)) (PreH12 : (x <= 128)) (PreH13 : (0 <= y)) (PreH14 : (y <= 128)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= score)) (PreH18 : (score <= (i * 1000000 ))) (PreH19 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_score_safety_wit_14 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i lx 0) > (x + d ))) (PreH2 : ((x - d ) <= (Znth i lx 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= score)) (PreH19 : (score <= (i * 1000000 ))) (PreH20 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition wireless_score_safety_wit_15 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i lx 0) > (x + d ))) (PreH2 : ((x - d ) <= (Znth i lx 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= score)) (PreH19 : (score <= (i * 1000000 ))) (PreH20 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_score_safety_wit_16 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) > (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition wireless_score_safety_wit_17 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) > (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  ((( &( "b" ) )) # Int  |-> (Znth i ly 0))
  **  (IntArray.full px n lx )
  **  ((( &( "a" ) )) # Int  |-> (Znth i lx 0))
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_score_entail_wit_1 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20)) (PreH3 : (1 <= d)) (PreH4 : (d <= 20)) (PreH5 : (WirelessPre lx ly lw n d )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH9 : (0 <= x)) (PreH10 : (x <= 128)) (PreH11 : (0 <= y)) (PreH12 : (y <= 128)),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "score" ) )) # Int  |-> 0)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
|--
  EX (i: Z)  (score: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= (i * 1000000 )) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i))) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)),
  TT && emp 
|--
  “ ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0)) <= (0 * 1000000 )) ”
  &&  “ (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0))) ”
  &&  “ (0 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0))) ”
  &&  “ (0 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0))) ”
  &&  “ (0 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0))) ”
  &&  emp
).

Definition wireless_score_entail_wit_1_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)),
  ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0)) <= (0 * 1000000 ))
.

Definition wireless_score_entail_wit_1_split_goal_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)),
  (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0)))
.

Definition wireless_score_entail_wit_1_split_goal_3 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)),
  (0 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0)))
.

Definition wireless_score_entail_wit_1_split_goal_4 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)),
  (0 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0)))
.

Definition wireless_score_entail_wit_1_split_goal_5 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)),
  (0 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (0)))
.

Definition wireless_score_entail_wit_2_1 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) <= (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full weight n lw )
  **  (IntArray.full py n ly )
  **  (IntArray.full px n lx )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "score" ) )) # Int  |-> (score + (Znth i lw 0) ))
|--
  EX (i_2: Z)  (score_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= score_2) ”
  &&  “ (score_2 <= (i_2 * 1000000 )) ”
  &&  “ (score_2 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i_2))) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "score" ) )) # Int  |-> score_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lx)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lw)) = n)) (PreH4 : ((Znth i ly 0) <= (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  TT && emp 
|--
  “ ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 )) ”
  &&  “ (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ ((score + (Znth i lw 0) ) = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ ((score + (Znth i lw 0) ) = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ ((score + (Znth i lw 0) ) = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  emp
).

Definition wireless_score_entail_wit_2_1_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lx)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lw)) = n)) (PreH4 : ((Znth i ly 0) <= (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 ))
.

Definition wireless_score_entail_wit_2_1_split_goal_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lx)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lw)) = n)) (PreH4 : ((Znth i ly 0) <= (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_1_split_goal_3 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lx)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lw)) = n)) (PreH4 : ((Znth i ly 0) <= (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  ((score + (Znth i lw 0) ) = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_1_split_goal_4 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lx)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lw)) = n)) (PreH4 : ((Znth i ly 0) <= (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  ((score + (Znth i lw 0) ) = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_1_split_goal_5 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lx)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lw)) = n)) (PreH4 : ((Znth i ly 0) <= (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  ((score + (Znth i lw 0) ) = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_2 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((y - d ) > (Znth i ly 0))) (PreH2 : ((Znth i lx 0) <= (x + d ))) (PreH3 : ((x - d ) <= (Znth i lx 0))) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 20)) (PreH7 : (1 <= d)) (PreH8 : (d <= 20)) (PreH9 : (WirelessPre lx ly lw n d )) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH13 : (0 <= x)) (PreH14 : (x <= 128)) (PreH15 : (0 <= y)) (PreH16 : (y <= 128)) (PreH17 : (0 <= i)) (PreH18 : (i <= n)) (PreH19 : (0 <= score)) (PreH20 : (score <= (i * 1000000 ))) (PreH21 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  (IntArray.full px n lx )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  EX (i_2: Z)  (score_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= score_2) ”
  &&  “ (score_2 <= (i_2 * 1000000 )) ”
  &&  “ (score_2 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i_2))) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "score" ) )) # Int  |-> score_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((y - d ) > (Znth i ly 0))) (PreH5 : ((Znth i lx 0) <= (x + d ))) (PreH6 : ((x - d ) <= (Znth i lx 0))) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 20)) (PreH10 : (1 <= d)) (PreH11 : (d <= 20)) (PreH12 : (WirelessPre lx ly lw n d )) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH16 : (0 <= x)) (PreH17 : (x <= 128)) (PreH18 : (0 <= y)) (PreH19 : (y <= 128)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= score)) (PreH23 : (score <= (i * 1000000 ))) (PreH24 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  TT && emp 
|--
  “ ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 )) ”
  &&  “ (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  emp
).

Definition wireless_score_entail_wit_2_2_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((y - d ) > (Znth i ly 0))) (PreH5 : ((Znth i lx 0) <= (x + d ))) (PreH6 : ((x - d ) <= (Znth i lx 0))) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 20)) (PreH10 : (1 <= d)) (PreH11 : (d <= 20)) (PreH12 : (WirelessPre lx ly lw n d )) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH16 : (0 <= x)) (PreH17 : (x <= 128)) (PreH18 : (0 <= y)) (PreH19 : (y <= 128)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= score)) (PreH23 : (score <= (i * 1000000 ))) (PreH24 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 ))
.

Definition wireless_score_entail_wit_2_2_split_goal_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((y - d ) > (Znth i ly 0))) (PreH5 : ((Znth i lx 0) <= (x + d ))) (PreH6 : ((x - d ) <= (Znth i lx 0))) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 20)) (PreH10 : (1 <= d)) (PreH11 : (d <= 20)) (PreH12 : (WirelessPre lx ly lw n d )) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH16 : (0 <= x)) (PreH17 : (x <= 128)) (PreH18 : (0 <= y)) (PreH19 : (y <= 128)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= score)) (PreH23 : (score <= (i * 1000000 ))) (PreH24 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_2_split_goal_3 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((y - d ) > (Znth i ly 0))) (PreH5 : ((Znth i lx 0) <= (x + d ))) (PreH6 : ((x - d ) <= (Znth i lx 0))) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 20)) (PreH10 : (1 <= d)) (PreH11 : (d <= 20)) (PreH12 : (WirelessPre lx ly lw n d )) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH16 : (0 <= x)) (PreH17 : (x <= 128)) (PreH18 : (0 <= y)) (PreH19 : (y <= 128)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= score)) (PreH23 : (score <= (i * 1000000 ))) (PreH24 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_2_split_goal_4 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((y - d ) > (Znth i ly 0))) (PreH5 : ((Znth i lx 0) <= (x + d ))) (PreH6 : ((x - d ) <= (Znth i lx 0))) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 20)) (PreH10 : (1 <= d)) (PreH11 : (d <= 20)) (PreH12 : (WirelessPre lx ly lw n d )) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH16 : (0 <= x)) (PreH17 : (x <= 128)) (PreH18 : (0 <= y)) (PreH19 : (y <= 128)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= score)) (PreH23 : (score <= (i * 1000000 ))) (PreH24 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_2_split_goal_5 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((y - d ) > (Znth i ly 0))) (PreH5 : ((Znth i lx 0) <= (x + d ))) (PreH6 : ((x - d ) <= (Znth i lx 0))) (PreH7 : (i < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 20)) (PreH10 : (1 <= d)) (PreH11 : (d <= 20)) (PreH12 : (WirelessPre lx ly lw n d )) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH16 : (0 <= x)) (PreH17 : (x <= 128)) (PreH18 : (0 <= y)) (PreH19 : (y <= 128)) (PreH20 : (0 <= i)) (PreH21 : (i <= n)) (PreH22 : (0 <= score)) (PreH23 : (score <= (i * 1000000 ))) (PreH24 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_3 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((x - d ) > (Znth i lx 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 20)) (PreH5 : (1 <= d)) (PreH6 : (d <= 20)) (PreH7 : (WirelessPre lx ly lw n d )) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH11 : (0 <= x)) (PreH12 : (x <= 128)) (PreH13 : (0 <= y)) (PreH14 : (y <= 128)) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= score)) (PreH18 : (score <= (i * 1000000 ))) (PreH19 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  (IntArray.full px n lx )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  EX (i_2: Z)  (score_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= score_2) ”
  &&  “ (score_2 <= (i_2 * 1000000 )) ”
  &&  “ (score_2 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i_2))) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "score" ) )) # Int  |-> score_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((x - d ) > (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  TT && emp 
|--
  “ ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 )) ”
  &&  “ (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  emp
).

Definition wireless_score_entail_wit_2_3_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((x - d ) > (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 ))
.

Definition wireless_score_entail_wit_2_3_split_goal_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((x - d ) > (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_3_split_goal_3 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((x - d ) > (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_3_split_goal_4 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((x - d ) > (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_3_split_goal_5 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((x - d ) > (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_4 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i lx 0) > (x + d ))) (PreH2 : ((x - d ) <= (Znth i lx 0))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH12 : (0 <= x)) (PreH13 : (x <= 128)) (PreH14 : (0 <= y)) (PreH15 : (y <= 128)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= score)) (PreH19 : (score <= (i * 1000000 ))) (PreH20 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  (IntArray.full px n lx )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  EX (i_2: Z)  (score_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= score_2) ”
  &&  “ (score_2 <= (i_2 * 1000000 )) ”
  &&  “ (score_2 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i_2))) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "score" ) )) # Int  |-> score_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i lx 0) > (x + d ))) (PreH5 : ((x - d ) <= (Znth i lx 0))) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 128)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= score)) (PreH22 : (score <= (i * 1000000 ))) (PreH23 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  TT && emp 
|--
  “ ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 )) ”
  &&  “ (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  emp
).

Definition wireless_score_entail_wit_2_4_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i lx 0) > (x + d ))) (PreH5 : ((x - d ) <= (Znth i lx 0))) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 128)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= score)) (PreH22 : (score <= (i * 1000000 ))) (PreH23 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 ))
.

Definition wireless_score_entail_wit_2_4_split_goal_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i lx 0) > (x + d ))) (PreH5 : ((x - d ) <= (Znth i lx 0))) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 128)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= score)) (PreH22 : (score <= (i * 1000000 ))) (PreH23 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_4_split_goal_3 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i lx 0) > (x + d ))) (PreH5 : ((x - d ) <= (Znth i lx 0))) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 128)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= score)) (PreH22 : (score <= (i * 1000000 ))) (PreH23 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_4_split_goal_4 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i lx 0) > (x + d ))) (PreH5 : ((x - d ) <= (Znth i lx 0))) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 128)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= score)) (PreH22 : (score <= (i * 1000000 ))) (PreH23 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_4_split_goal_5 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i lx 0) > (x + d ))) (PreH5 : ((x - d ) <= (Znth i lx 0))) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 128)) (PreH19 : (0 <= i)) (PreH20 : (i <= n)) (PreH21 : (0 <= score)) (PreH22 : (score <= (i * 1000000 ))) (PreH23 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_5 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) > (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  (IntArray.full px n lx )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "score" ) )) # Int  |-> score)
  **  (IntArray.full weight n lw )
|--
  EX (i_2: Z)  (score_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (0 <= score_2) ”
  &&  “ (score_2 <= (i_2 * 1000000 )) ”
  &&  “ (score_2 = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i_2))) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "score" ) )) # Int  |-> score_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i ly 0) > (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  TT && emp 
|--
  “ ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 )) ”
  &&  “ (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 )))) ”
  &&  emp
).

Definition wireless_score_entail_wit_2_5_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i ly 0) > (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  ((WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))) <= ((i + 1 ) * 1000000 ))
.

Definition wireless_score_entail_wit_2_5_split_goal_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i ly 0) > (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (0 <= (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_5_split_goal_3 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i ly 0) > (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_5_split_goal_4 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i ly 0) > (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_entail_wit_2_5_split_goal_5 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (lx)) = n)) (PreH3 : (((@Zlength Z) (ly)) = n)) (PreH4 : ((Znth i ly 0) > (y + d ))) (PreH5 : ((y - d ) <= (Znth i ly 0))) (PreH6 : ((Znth i lx 0) <= (x + d ))) (PreH7 : ((x - d ) <= (Znth i lx 0))) (PreH8 : (i < n)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 128)) (PreH21 : (0 <= i)) (PreH22 : (i <= n)) (PreH23 : (0 <= score)) (PreH24 : (score <= (i * 1000000 ))) (PreH25 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) ((i + 1 ))))
.

Definition wireless_score_return_wit_1 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 128)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= score)) (PreH17 : (score <= (i * 1000000 ))) (PreH18 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
|--
  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n))) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= (n * 1000000 )) ”
  &&  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 128)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= score)) (PreH17 : (score <= (i * 1000000 ))) (PreH18 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  TT && emp 
|--
  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n))) ”
  &&  emp
).

Definition wireless_score_return_wit_1_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 128)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= score)) (PreH17 : (score <= (i * 1000000 ))) (PreH18 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))
.

Definition wireless_score_partial_solve_wit_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 128)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= score)) (PreH17 : (score <= (i * 1000000 ))) (PreH18 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= (i * 1000000 )) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i))) ”
  &&  (((px + (i * sizeof(INT)))) # Int  |-> (Znth i lx 0))
  **  (IntArray.missing_i px i 0 n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
.

Definition wireless_score_partial_solve_wit_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 128)) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= score)) (PreH17 : (score <= (i * 1000000 ))) (PreH18 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= (i * 1000000 )) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i))) ”
  &&  (((py + (i * sizeof(INT)))) # Int  |-> (Znth i ly 0))
  **  (IntArray.missing_i py i 0 n ly )
  **  (IntArray.full px n lx )
  **  (IntArray.full weight n lw )
.

Definition wireless_score_partial_solve_wit_3 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (x: Z) (y: Z) (i: Z) (score: Z)  (PreH1 : ((Znth i ly 0) <= (y + d ))) (PreH2 : ((y - d ) <= (Znth i ly 0))) (PreH3 : ((Znth i lx 0) <= (x + d ))) (PreH4 : ((x - d ) <= (Znth i lx 0))) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 128)) (PreH18 : (0 <= i)) (PreH19 : (i <= n)) (PreH20 : (0 <= score)) (PreH21 : (score <= (i * 1000000 ))) (PreH22 : (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i)))),
  (IntArray.full py n ly )
  **  (IntArray.full px n lx )
  **  (IntArray.full weight n lw )
|--
  “ ((Znth i ly 0) <= (y + d )) ”
  &&  “ ((y - d ) <= (Znth i ly 0)) ”
  &&  “ ((Znth i lx 0) <= (x + d )) ”
  &&  “ ((x - d ) <= (Znth i lx 0)) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= (i * 1000000 )) ”
  &&  “ (score = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (i))) ”
  &&  (((weight + (i * sizeof(INT)))) # Int  |-> (Znth i lw 0))
  **  (IntArray.missing_i weight i 0 n lw )
  **  (IntArray.full py n ly )
  **  (IntArray.full px n lx )
.

(*----- Function wireless -----*)

Definition wireless_safety_wit_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20)) (PreH3 : (1 <= d)) (PreH4 : (d <= 20)) (PreH5 : (WirelessPre lx ly lw n d )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))),
  ((( &( "maximum" ) )) # Int  |->_)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition wireless_safety_wit_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20)) (PreH3 : (1 <= d)) (PreH4 : (d <= 20)) (PreH5 : (WirelessPre lx ly lw n d )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "maximum" ) )) # Int  |-> 0)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition wireless_safety_wit_3 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20)) (PreH3 : (1 <= d)) (PreH4 : (d <= 20)) (PreH5 : (WirelessPre lx ly lw n d )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "maximum" ) )) # Int  |-> 0)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition wireless_safety_wit_4 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (maximum: Z) (count: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20)) (PreH3 : (1 <= d)) (PreH4 : (d <= 20)) (PreH5 : (WirelessPre lx ly lw n d )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH9 : (0 <= x)) (PreH10 : (x <= 129)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= (n * 1000000 ))) (PreH13 : (0 <= count)) (PreH14 : (count <= (129 * x ))) (PreH15 : (WirelessPrefix lx ly lw d x 0 maximum count )),
  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (128 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 128) ”
.

Definition wireless_safety_wit_5 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (maximum: Z) (count: Z)  (PreH1 : (x <= 128)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 129)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= (n * 1000000 ))) (PreH14 : (0 <= count)) (PreH15 : (count <= (129 * x ))) (PreH16 : (WirelessPrefix lx ly lw d x 0 maximum count )),
  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition wireless_safety_wit_6 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20)) (PreH3 : (1 <= d)) (PreH4 : (d <= 20)) (PreH5 : (WirelessPre lx ly lw n d )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH9 : (0 <= x)) (PreH10 : (x <= 128)) (PreH11 : (0 <= y)) (PreH12 : (y <= 129)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= (n * 1000000 ))) (PreH15 : (0 <= count)) (PreH16 : (count <= ((129 * x ) + y ))) (PreH17 : (WirelessPrefix lx ly lw d x y maximum count )),
  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (128 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 128) ”
.

Definition wireless_safety_wit_7 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval > maximum)) (PreH2 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (n * 1000000 ))) (PreH5 : (y <= 128)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 129)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= (n * 1000000 ))) (PreH20 : (0 <= count)) (PreH21 : (count <= ((129 * x ) + y ))) (PreH22 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "score" ) )) # Int  |-> retval)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_safety_wit_8 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval = maximum)) (PreH2 : (retval <= maximum)) (PreH3 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= (n * 1000000 ))) (PreH6 : (y <= 128)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 129)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= (n * 1000000 ))) (PreH21 : (0 <= count)) (PreH22 : (count <= ((129 * x ) + y ))) (PreH23 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "score" ) )) # Int  |-> retval)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ ((count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition wireless_safety_wit_9 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval = maximum)) (PreH2 : (retval <= maximum)) (PreH3 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= (n * 1000000 ))) (PreH6 : (y <= 128)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 129)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= (n * 1000000 ))) (PreH21 : (0 <= count)) (PreH22 : (count <= ((129 * x ) + y ))) (PreH23 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "score" ) )) # Int  |-> retval)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_safety_wit_10 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval > maximum)) (PreH2 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (n * 1000000 ))) (PreH5 : (y <= 128)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 129)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= (n * 1000000 ))) (PreH20 : (0 <= count)) (PreH21 : (count <= ((129 * x ) + y ))) (PreH22 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "score" ) )) # Int  |-> retval)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> 1)
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ ((y + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition wireless_safety_wit_11 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval > maximum)) (PreH2 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (n * 1000000 ))) (PreH5 : (y <= 128)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 129)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= (n * 1000000 ))) (PreH20 : (0 <= count)) (PreH21 : (count <= ((129 * x ) + y ))) (PreH22 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "score" ) )) # Int  |-> retval)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> 1)
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_safety_wit_12 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval = maximum)) (PreH2 : (retval <= maximum)) (PreH3 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= (n * 1000000 ))) (PreH6 : (y <= 128)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 129)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= (n * 1000000 ))) (PreH21 : (0 <= count)) (PreH22 : (count <= ((129 * x ) + y ))) (PreH23 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "score" ) )) # Int  |-> retval)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ ((y + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition wireless_safety_wit_13 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval = maximum)) (PreH2 : (retval <= maximum)) (PreH3 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= (n * 1000000 ))) (PreH6 : (y <= 128)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 129)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= (n * 1000000 ))) (PreH21 : (0 <= count)) (PreH22 : (count <= ((129 * x ) + y ))) (PreH23 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "score" ) )) # Int  |-> retval)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_safety_wit_14 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval <> maximum)) (PreH2 : (retval <= maximum)) (PreH3 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= (n * 1000000 ))) (PreH6 : (y <= 128)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 129)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= (n * 1000000 ))) (PreH21 : (0 <= count)) (PreH22 : (count <= ((129 * x ) + y ))) (PreH23 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "score" ) )) # Int  |-> retval)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ ((y + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition wireless_safety_wit_15 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval <> maximum)) (PreH2 : (retval <= maximum)) (PreH3 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= (n * 1000000 ))) (PreH6 : (y <= 128)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 129)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= (n * 1000000 ))) (PreH21 : (0 <= count)) (PreH22 : (count <= ((129 * x ) + y ))) (PreH23 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "score" ) )) # Int  |-> retval)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_safety_wit_16 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z)  (PreH1 : (y > 128)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 129)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= (n * 1000000 ))) (PreH16 : (0 <= count)) (PreH17 : (count <= ((129 * x ) + y ))) (PreH18 : (WirelessPrefix lx ly lw d x y maximum count )),
  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ ((x + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition wireless_safety_wit_17 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z)  (PreH1 : (y > 128)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 129)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= (n * 1000000 ))) (PreH16 : (0 <= count)) (PreH17 : (count <= ((129 * x ) + y ))) (PreH18 : (WirelessPrefix lx ly lw d x y maximum count )),
  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition wireless_entail_wit_1 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 20)) (PreH3 : (1 <= d)) (PreH4 : (d <= 20)) (PreH5 : (WirelessPre lx ly lw n d )) (PreH6 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))),
  ((( &( "x" ) )) # Int  |-> 0)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "maximum" ) )) # Int  |-> 0)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  EX (x: Z)  (maximum: Z)  (count: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 129) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (n * 1000000 )) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= (129 * x )) ”
  &&  “ (WirelessPrefix lx ly lw d x 0 maximum count ) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))),
  TT && emp 
|--
  “ (WirelessPrefix lx ly lw d 0 0 0 0 ) ”
  &&  emp
).

Definition wireless_entail_wit_1_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 20)) (PreH6 : (1 <= d)) (PreH7 : (d <= 20)) (PreH8 : (WirelessPre lx ly lw n d )) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))),
  (WirelessPrefix lx ly lw d 0 0 0 0 )
.

Definition wireless_entail_wit_2 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (maximum: Z) (count: Z)  (PreH1 : (x <= 128)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 129)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= (n * 1000000 ))) (PreH14 : (0 <= count)) (PreH15 : (count <= (129 * x ))) (PreH16 : (WirelessPrefix lx ly lw d x 0 maximum count )),
  ((( &( "y" ) )) # Int  |-> 0)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  EX (x_2: Z)  (y: Z)  (maximum_2: Z)  (count_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 129) ”
  &&  “ (0 <= maximum_2) ”
  &&  “ (maximum_2 <= (n * 1000000 )) ”
  &&  “ (0 <= count_2) ”
  &&  “ (count_2 <= ((129 * x_2 ) + y )) ”
  &&  “ (WirelessPrefix lx ly lw d x_2 y maximum_2 count_2 ) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "maximum" ) )) # Int  |-> maximum_2)
  **  ((( &( "count" ) )) # Int  |-> count_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
.

Definition wireless_entail_wit_3_1 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval > maximum)) (PreH2 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= (n * 1000000 ))) (PreH5 : (y <= 128)) (PreH6 : (1 <= n)) (PreH7 : (n <= 20)) (PreH8 : (1 <= d)) (PreH9 : (d <= 20)) (PreH10 : (WirelessPre lx ly lw n d )) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH14 : (0 <= x)) (PreH15 : (x <= 128)) (PreH16 : (0 <= y)) (PreH17 : (y <= 129)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= (n * 1000000 ))) (PreH20 : (0 <= count)) (PreH21 : (count <= ((129 * x ) + y ))) (PreH22 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> (y + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> retval)
  **  ((( &( "count" ) )) # Int  |-> 1)
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  EX (x_2: Z)  (y_2: Z)  (maximum_2: Z)  (count_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= 128) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 <= 129) ”
  &&  “ (0 <= maximum_2) ”
  &&  “ (maximum_2 <= (n * 1000000 )) ”
  &&  “ (0 <= count_2) ”
  &&  “ (count_2 <= ((129 * x_2 ) + y_2 )) ”
  &&  “ (WirelessPrefix lx ly lw d x_2 y_2 maximum_2 count_2 ) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "maximum" ) )) # Int  |-> maximum_2)
  **  ((( &( "count" ) )) # Int  |-> count_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (retval > maximum)) (PreH5 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= (n * 1000000 ))) (PreH8 : (y <= 128)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 129)) (PreH21 : (0 <= maximum)) (PreH22 : (maximum <= (n * 1000000 ))) (PreH23 : (0 <= count)) (PreH24 : (count <= ((129 * x ) + y ))) (PreH25 : (WirelessPrefix lx ly lw d x y maximum count )),
  TT && emp 
|--
  “ (WirelessPrefix lx ly lw d x (y + 1 ) retval 1 ) ”
  &&  emp
).

Definition wireless_entail_wit_3_1_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (retval > maximum)) (PreH5 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= (n * 1000000 ))) (PreH8 : (y <= 128)) (PreH9 : (1 <= n)) (PreH10 : (n <= 20)) (PreH11 : (1 <= d)) (PreH12 : (d <= 20)) (PreH13 : (WirelessPre lx ly lw n d )) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH17 : (0 <= x)) (PreH18 : (x <= 128)) (PreH19 : (0 <= y)) (PreH20 : (y <= 129)) (PreH21 : (0 <= maximum)) (PreH22 : (maximum <= (n * 1000000 ))) (PreH23 : (0 <= count)) (PreH24 : (count <= ((129 * x ) + y ))) (PreH25 : (WirelessPrefix lx ly lw d x y maximum count )),
  (WirelessPrefix lx ly lw d x (y + 1 ) retval 1 )
.

Definition wireless_entail_wit_3_2 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval = maximum)) (PreH2 : (retval <= maximum)) (PreH3 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= (n * 1000000 ))) (PreH6 : (y <= 128)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 129)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= (n * 1000000 ))) (PreH21 : (0 <= count)) (PreH22 : (count <= ((129 * x ) + y ))) (PreH23 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> (y + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  EX (x_2: Z)  (y_2: Z)  (maximum_2: Z)  (count_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= 128) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 <= 129) ”
  &&  “ (0 <= maximum_2) ”
  &&  “ (maximum_2 <= (n * 1000000 )) ”
  &&  “ (0 <= count_2) ”
  &&  “ (count_2 <= ((129 * x_2 ) + y_2 )) ”
  &&  “ (WirelessPrefix lx ly lw d x_2 y_2 maximum_2 count_2 ) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "maximum" ) )) # Int  |-> maximum_2)
  **  ((( &( "count" ) )) # Int  |-> count_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (retval = maximum)) (PreH5 : (retval <= maximum)) (PreH6 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= (n * 1000000 ))) (PreH9 : (y <= 128)) (PreH10 : (1 <= n)) (PreH11 : (n <= 20)) (PreH12 : (1 <= d)) (PreH13 : (d <= 20)) (PreH14 : (WirelessPre lx ly lw n d )) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH18 : (0 <= x)) (PreH19 : (x <= 128)) (PreH20 : (0 <= y)) (PreH21 : (y <= 129)) (PreH22 : (0 <= maximum)) (PreH23 : (maximum <= (n * 1000000 ))) (PreH24 : (0 <= count)) (PreH25 : (count <= ((129 * x ) + y ))) (PreH26 : (WirelessPrefix lx ly lw d x y maximum count )),
  TT && emp 
|--
  “ (WirelessPrefix lx ly lw d x (y + 1 ) maximum (count + 1 ) ) ”
  &&  emp
).

Definition wireless_entail_wit_3_2_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (retval = maximum)) (PreH5 : (retval <= maximum)) (PreH6 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= (n * 1000000 ))) (PreH9 : (y <= 128)) (PreH10 : (1 <= n)) (PreH11 : (n <= 20)) (PreH12 : (1 <= d)) (PreH13 : (d <= 20)) (PreH14 : (WirelessPre lx ly lw n d )) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH18 : (0 <= x)) (PreH19 : (x <= 128)) (PreH20 : (0 <= y)) (PreH21 : (y <= 129)) (PreH22 : (0 <= maximum)) (PreH23 : (maximum <= (n * 1000000 ))) (PreH24 : (0 <= count)) (PreH25 : (count <= ((129 * x ) + y ))) (PreH26 : (WirelessPrefix lx ly lw d x y maximum count )),
  (WirelessPrefix lx ly lw d x (y + 1 ) maximum (count + 1 ) )
.

Definition wireless_entail_wit_3_3 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (retval <> maximum)) (PreH2 : (retval <= maximum)) (PreH3 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= (n * 1000000 ))) (PreH6 : (y <= 128)) (PreH7 : (1 <= n)) (PreH8 : (n <= 20)) (PreH9 : (1 <= d)) (PreH10 : (d <= 20)) (PreH11 : (WirelessPre lx ly lw n d )) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH13 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH14 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH15 : (0 <= x)) (PreH16 : (x <= 128)) (PreH17 : (0 <= y)) (PreH18 : (y <= 129)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= (n * 1000000 ))) (PreH21 : (0 <= count)) (PreH22 : (count <= ((129 * x ) + y ))) (PreH23 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> (y + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  EX (x_2: Z)  (y_2: Z)  (maximum_2: Z)  (count_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= 128) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 <= 129) ”
  &&  “ (0 <= maximum_2) ”
  &&  “ (maximum_2 <= (n * 1000000 )) ”
  &&  “ (0 <= count_2) ”
  &&  “ (count_2 <= ((129 * x_2 ) + y_2 )) ”
  &&  “ (WirelessPrefix lx ly lw d x_2 y_2 maximum_2 count_2 ) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "y" ) )) # Int  |-> y_2)
  **  ((( &( "maximum" ) )) # Int  |-> maximum_2)
  **  ((( &( "count" ) )) # Int  |-> count_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (retval <> maximum)) (PreH5 : (retval <= maximum)) (PreH6 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= (n * 1000000 ))) (PreH9 : (y <= 128)) (PreH10 : (1 <= n)) (PreH11 : (n <= 20)) (PreH12 : (1 <= d)) (PreH13 : (d <= 20)) (PreH14 : (WirelessPre lx ly lw n d )) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH18 : (0 <= x)) (PreH19 : (x <= 128)) (PreH20 : (0 <= y)) (PreH21 : (y <= 129)) (PreH22 : (0 <= maximum)) (PreH23 : (maximum <= (n * 1000000 ))) (PreH24 : (0 <= count)) (PreH25 : (count <= ((129 * x ) + y ))) (PreH26 : (WirelessPrefix lx ly lw d x y maximum count )),
  TT && emp 
|--
  “ (WirelessPrefix lx ly lw d x (y + 1 ) maximum count ) ”
  &&  emp
).

Definition wireless_entail_wit_3_3_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (maximum: Z) (count: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (retval <> maximum)) (PreH5 : (retval <= maximum)) (PreH6 : (retval = (WirelessCoverage (lx) (ly) (lw) (d) (x) (y) (n)))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= (n * 1000000 ))) (PreH9 : (y <= 128)) (PreH10 : (1 <= n)) (PreH11 : (n <= 20)) (PreH12 : (1 <= d)) (PreH13 : (d <= 20)) (PreH14 : (WirelessPre lx ly lw n d )) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH18 : (0 <= x)) (PreH19 : (x <= 128)) (PreH20 : (0 <= y)) (PreH21 : (y <= 129)) (PreH22 : (0 <= maximum)) (PreH23 : (maximum <= (n * 1000000 ))) (PreH24 : (0 <= count)) (PreH25 : (count <= ((129 * x ) + y ))) (PreH26 : (WirelessPrefix lx ly lw d x y maximum count )),
  (WirelessPrefix lx ly lw d x (y + 1 ) maximum count )
.

Definition wireless_entail_wit_4 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z)  (PreH1 : (y > 128)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 129)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= (n * 1000000 ))) (PreH16 : (0 <= count)) (PreH17 : (count <= ((129 * x ) + y ))) (PreH18 : (WirelessPrefix lx ly lw d x y maximum count )),
  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> (x + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  EX (x_2: Z)  (maximum_2: Z)  (count_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= 129) ”
  &&  “ (0 <= maximum_2) ”
  &&  “ (maximum_2 <= (n * 1000000 )) ”
  &&  “ (0 <= count_2) ”
  &&  “ (count_2 <= (129 * x_2 )) ”
  &&  “ (WirelessPrefix lx ly lw d x_2 0 maximum_2 count_2 ) ”
  &&  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "out_count" ) )) # Ptr  |-> out_count)
  **  ((( &( "out_max" ) )) # Ptr  |-> out_max)
  **  ((( &( "x" ) )) # Int  |-> x_2)
  **  ((( &( "maximum" ) )) # Int  |-> maximum_2)
  **  ((( &( "count" ) )) # Int  |-> count_2)
  **  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (maximum: Z) (count: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (y > 128)) (PreH5 : (1 <= n)) (PreH6 : (n <= 20)) (PreH7 : (1 <= d)) (PreH8 : (d <= 20)) (PreH9 : (WirelessPre lx ly lw n d )) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH13 : (0 <= x)) (PreH14 : (x <= 128)) (PreH15 : (0 <= y)) (PreH16 : (y <= 129)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= (n * 1000000 ))) (PreH19 : (0 <= count)) (PreH20 : (count <= ((129 * x ) + y ))) (PreH21 : (WirelessPrefix lx ly lw d x y maximum count )),
  TT && emp 
|--
  “ (WirelessPrefix lx ly lw d (x + 1 ) 0 maximum count ) ”
  &&  emp
).

Definition wireless_entail_wit_4_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (y: Z) (maximum: Z) (count: Z)  (PreH1 : (((@Zlength Z) (lw)) = n)) (PreH2 : (((@Zlength Z) (ly)) = n)) (PreH3 : (((@Zlength Z) (lx)) = n)) (PreH4 : (y > 128)) (PreH5 : (1 <= n)) (PreH6 : (n <= 20)) (PreH7 : (1 <= d)) (PreH8 : (d <= 20)) (PreH9 : (WirelessPre lx ly lw n d )) (PreH10 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH11 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH13 : (0 <= x)) (PreH14 : (x <= 128)) (PreH15 : (0 <= y)) (PreH16 : (y <= 129)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= (n * 1000000 ))) (PreH19 : (0 <= count)) (PreH20 : (count <= ((129 * x ) + y ))) (PreH21 : (WirelessPrefix lx ly lw d x y maximum count )),
  (WirelessPrefix lx ly lw d (x + 1 ) 0 maximum count )
.

Definition wireless_return_wit_1 :=
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (maximum: Z) (count: Z)  (PreH1 : (x > 128)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 129)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= (n * 1000000 ))) (PreH14 : (0 <= count)) (PreH15 : (count <= (129 * x ))) (PreH16 : (WirelessPrefix lx ly lw d x 0 maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |-> count)
  **  ((out_max) # Int  |-> maximum)
|--
  EX (ways: Z)  (best: Z) ,
  “ (WirelessSpec lx ly lw d ways best ) ”
  &&  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |-> ways)
  **  ((out_max) # Int  |-> best)
) \/
(
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (maximum: Z) (count: Z)  (PreH1 : (x > 128)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 129)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= (n * 1000000 ))) (PreH14 : (0 <= count)) (PreH15 : (count <= (129 * x ))) (PreH16 : (WirelessPrefix lx ly lw d x 0 maximum count )),
  TT && emp 
|--
  “ (WirelessSpec lx ly lw d count maximum ) ”
  &&  emp
).

Definition wireless_return_wit_1_split_goal_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (n: Z) (d: Z) (x: Z) (maximum: Z) (count: Z)  (PreH1 : (x > 128)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 129)) (PreH12 : (0 <= maximum)) (PreH13 : (maximum <= (n * 1000000 ))) (PreH14 : (0 <= count)) (PreH15 : (count <= (129 * x ))) (PreH16 : (WirelessPrefix lx ly lw d x 0 maximum count )),
  (WirelessSpec lx ly lw d count maximum )
.

Definition wireless_partial_solve_wit_1 :=
forall (lx: (@list Z)) (ly: (@list Z)) (lw: (@list Z)) (px: Z) (py: Z) (weight: Z) (n: Z) (d: Z) (out_count: Z) (out_max: Z) (x: Z) (y: Z) (maximum: Z) (count: Z)  (PreH1 : (y <= 128)) (PreH2 : (1 <= n)) (PreH3 : (n <= 20)) (PreH4 : (1 <= d)) (PreH5 : (d <= 20)) (PreH6 : (WirelessPre lx ly lw n d )) (PreH7 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128)))) (PreH8 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128)))) (PreH9 : forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000)))) (PreH10 : (0 <= x)) (PreH11 : (x <= 128)) (PreH12 : (0 <= y)) (PreH13 : (y <= 129)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= (n * 1000000 ))) (PreH16 : (0 <= count)) (PreH17 : (count <= ((129 * x ) + y ))) (PreH18 : (WirelessPrefix lx ly lw d x y maximum count )),
  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
|--
  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 128) ”
  &&  “ (y <= 128) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 20) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= 20) ”
  &&  “ (WirelessPre lx ly lw n d ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (lx) (0))) /\ (((@Znth Z) (q) (lx) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((0 <= ((@Znth Z) (q) (ly) (0))) /\ (((@Znth Z) (q) (ly) (0)) <= 128))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < n)) -> ((1 <= ((@Znth Z) (q) (lw) (0))) /\ (((@Znth Z) (q) (lw) (0)) <= 1000000))) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 128) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 129) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (n * 1000000 )) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= ((129 * x ) + y )) ”
  &&  “ (WirelessPrefix lx ly lw d x y maximum count ) ”
  &&  (IntArray.full px n lx )
  **  (IntArray.full py n ly )
  **  (IntArray.full weight n lw )
  **  ((out_count) # Int  |->_)
  **  ((out_max) # Int  |->_)
.

Module Type VC_Correct.


Axiom proof_of_wireless_score_safety_wit_1 : wireless_score_safety_wit_1.
Axiom proof_of_wireless_score_safety_wit_2 : wireless_score_safety_wit_2.
Axiom proof_of_wireless_score_safety_wit_3 : wireless_score_safety_wit_3.
Axiom proof_of_wireless_score_safety_wit_4 : wireless_score_safety_wit_4.
Axiom proof_of_wireless_score_safety_wit_5 : wireless_score_safety_wit_5.
Axiom proof_of_wireless_score_safety_wit_6 : wireless_score_safety_wit_6.
Axiom proof_of_wireless_score_safety_wit_7 : wireless_score_safety_wit_7.
Axiom proof_of_wireless_score_safety_wit_8 : wireless_score_safety_wit_8.
Axiom proof_of_wireless_score_safety_wit_9 : wireless_score_safety_wit_9.
Axiom proof_of_wireless_score_safety_wit_10 : wireless_score_safety_wit_10.
Axiom proof_of_wireless_score_safety_wit_11 : wireless_score_safety_wit_11.
Axiom proof_of_wireless_score_safety_wit_12 : wireless_score_safety_wit_12.
Axiom proof_of_wireless_score_safety_wit_13 : wireless_score_safety_wit_13.
Axiom proof_of_wireless_score_safety_wit_14 : wireless_score_safety_wit_14.
Axiom proof_of_wireless_score_safety_wit_15 : wireless_score_safety_wit_15.
Axiom proof_of_wireless_score_safety_wit_16 : wireless_score_safety_wit_16.
Axiom proof_of_wireless_score_safety_wit_17 : wireless_score_safety_wit_17.
Axiom proof_of_wireless_score_entail_wit_1 : wireless_score_entail_wit_1.
Axiom proof_of_wireless_score_entail_wit_2_1 : wireless_score_entail_wit_2_1.
Axiom proof_of_wireless_score_entail_wit_2_2 : wireless_score_entail_wit_2_2.
Axiom proof_of_wireless_score_entail_wit_2_3 : wireless_score_entail_wit_2_3.
Axiom proof_of_wireless_score_entail_wit_2_4 : wireless_score_entail_wit_2_4.
Axiom proof_of_wireless_score_entail_wit_2_5 : wireless_score_entail_wit_2_5.
Axiom proof_of_wireless_score_return_wit_1 : wireless_score_return_wit_1.
Axiom proof_of_wireless_score_partial_solve_wit_1 : wireless_score_partial_solve_wit_1.
Axiom proof_of_wireless_score_partial_solve_wit_2 : wireless_score_partial_solve_wit_2.
Axiom proof_of_wireless_score_partial_solve_wit_3 : wireless_score_partial_solve_wit_3.
Axiom proof_of_wireless_safety_wit_1 : wireless_safety_wit_1.
Axiom proof_of_wireless_safety_wit_2 : wireless_safety_wit_2.
Axiom proof_of_wireless_safety_wit_3 : wireless_safety_wit_3.
Axiom proof_of_wireless_safety_wit_4 : wireless_safety_wit_4.
Axiom proof_of_wireless_safety_wit_5 : wireless_safety_wit_5.
Axiom proof_of_wireless_safety_wit_6 : wireless_safety_wit_6.
Axiom proof_of_wireless_safety_wit_7 : wireless_safety_wit_7.
Axiom proof_of_wireless_safety_wit_8 : wireless_safety_wit_8.
Axiom proof_of_wireless_safety_wit_9 : wireless_safety_wit_9.
Axiom proof_of_wireless_safety_wit_10 : wireless_safety_wit_10.
Axiom proof_of_wireless_safety_wit_11 : wireless_safety_wit_11.
Axiom proof_of_wireless_safety_wit_12 : wireless_safety_wit_12.
Axiom proof_of_wireless_safety_wit_13 : wireless_safety_wit_13.
Axiom proof_of_wireless_safety_wit_14 : wireless_safety_wit_14.
Axiom proof_of_wireless_safety_wit_15 : wireless_safety_wit_15.
Axiom proof_of_wireless_safety_wit_16 : wireless_safety_wit_16.
Axiom proof_of_wireless_safety_wit_17 : wireless_safety_wit_17.
Axiom proof_of_wireless_entail_wit_1 : wireless_entail_wit_1.
Axiom proof_of_wireless_entail_wit_2 : wireless_entail_wit_2.
Axiom proof_of_wireless_entail_wit_3_1 : wireless_entail_wit_3_1.
Axiom proof_of_wireless_entail_wit_3_2 : wireless_entail_wit_3_2.
Axiom proof_of_wireless_entail_wit_3_3 : wireless_entail_wit_3_3.
Axiom proof_of_wireless_entail_wit_4 : wireless_entail_wit_4.
Axiom proof_of_wireless_return_wit_1 : wireless_return_wit_1.
Axiom proof_of_wireless_partial_solve_wit_1 : wireless_partial_solve_wit_1.

End VC_Correct.
