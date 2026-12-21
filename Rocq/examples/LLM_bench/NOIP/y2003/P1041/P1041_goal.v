From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1041 Require Import P1041_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1041 Require Import P1041_c_program_spec.
Import P1041_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1041.P1041_lib.
Local Open Scope sac_scope.

(*----- Function p1041_max_saved -----*)

Definition p1041_max_saved_safety_wit_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 300)) (PreH3 : (1 <= level)) (PreH4 : (level <= n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH6 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH7 : (PreorderTree ds ends n )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1041_max_saved_safety_wit_2 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 300)) (PreH3 : (1 <= level)) (PreH4 : (level <= n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH6 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH7 : (PreorderTree ds ends n )),
  ((( &( "vertex" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_3 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) = level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  ((( &( "covered" ) )) # Int  |->_)
  **  (IntArray.full depth n ds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p1041_max_saved_safety_wit_4 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) = level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "covered" ) )) # Int  |-> 0)
  **  (IntArray.full depth n ds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_5 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex < (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
  **  ((( &( "cut" ) )) # Int  |-> (Znth d cs 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_6 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex < (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> 1)
  **  (IntArray.full depth n ds )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition p1041_max_saved_safety_wit_7 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex < (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> 1)
  **  (IntArray.full depth n ds )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_8 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : ((Znth d cs 0) > vertex)) (PreH2 : (d < level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition p1041_max_saved_safety_wit_9 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : ((Znth d cs 0) > vertex)) (PreH2 : (d < level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_10 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex >= (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition p1041_max_saved_safety_wit_11 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex >= (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_12 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered = 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  ((( &( "saved" ) )) # Int  |->_)
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  ((( &( "previous" ) )) # Int  |-> (Znth level cs 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
|--
  “ (((Znth vertex ends 0) - vertex ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth vertex ends 0) - vertex )) ”
.

Definition p1041_max_saved_safety_wit_13 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH3 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH4 : (covered = 0)) (PreH5 : (d >= level)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300)) (PreH8 : (1 <= level)) (PreH9 : (level < n)) (PreH10 : (1 <= vertex)) (PreH11 : (vertex < n)) (PreH12 : ((Znth vertex ds 0) = level)) (PreH13 : (1 <= d)) (PreH14 : (d <= level)) (PreH15 : (0 <= best)) (PreH16 : (best <= (n * (n - level ) ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH18 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH19 : (0 <= covered)) (PreH20 : (covered <= 1)) (PreH21 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH22 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH23 : (PreorderTree ds ends n )) (PreH24 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  ((( &( "saved" ) )) # Int  |-> ((Znth vertex ends 0) - vertex ))
  **  ((( &( "previous" ) )) # Int  |-> (Znth level cs 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
|--
  “ ((((Znth vertex ends 0) - vertex ) + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth vertex ends 0) - vertex ) + retval )) ”
.

Definition p1041_max_saved_safety_wit_14 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered = 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  ((( &( "saved" ) )) # Int  |-> ((Znth vertex ends 0) - vertex ))
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  ((( &( "previous" ) )) # Int  |-> (Znth level cs 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
|--
  “ ((level + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p1041_max_saved_safety_wit_15 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered = 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  ((( &( "saved" ) )) # Int  |-> ((Znth vertex ends 0) - vertex ))
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  ((( &( "previous" ) )) # Int  |-> (Znth level cs 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_16 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) > best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n ((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> (((Znth vertex ends 0) - vertex ) + retval ))
|--
  “ ((vertex + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + 1 )) ”
.

Definition p1041_max_saved_safety_wit_17 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) > best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n ((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> (((Znth vertex ends 0) - vertex ) + retval ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_18 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) <= best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n ((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((vertex + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + 1 )) ”
.

Definition p1041_max_saved_safety_wit_19 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) <= best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n ((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_20 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered <> 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ ((vertex + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + 1 )) ”
.

Definition p1041_max_saved_safety_wit_21 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered <> 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_safety_wit_22 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) <> level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ ((vertex + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + 1 )) ”
.

Definition p1041_max_saved_safety_wit_23 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) <> level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p1041_max_saved_entail_wit_1 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 300)) (PreH3 : (1 <= level)) (PreH4 : (level <= n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH6 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH7 : (PreorderTree ds ends n )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level 1 0 ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 300)) (PreH3 : (1 <= level)) (PreH4 : (level <= n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH6 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH7 : (PreorderTree ds ends n )),
  TT && emp 
|--
  “ (BestPrefix ds ends cs n level 1 0 ) ”
  &&  “ (0 <= (n * (n - level ) )) ”
  &&  emp
).

Definition p1041_max_saved_entail_wit_1_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 300)) (PreH3 : (1 <= level)) (PreH4 : (level <= n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH6 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH7 : (PreorderTree ds ends n )),
  (BestPrefix ds ends cs n level 1 0 )
.

Definition p1041_max_saved_entail_wit_1_split_goal_2 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 300)) (PreH3 : (1 <= level)) (PreH4 : (level <= n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH6 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH7 : (PreorderTree ds ends n )),
  (0 <= (n * (n - level ) ))
.

Definition p1041_max_saved_entail_wit_2 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) = level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 0) -> (Uncovered ends cs 1 vertex )) ”
  &&  “ ((0 = 1) -> ~((Uncovered ends cs 1 vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) = level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  TT && emp 
|--
  “ ((0 = 0) -> (Uncovered ends cs 1 vertex )) ”
  &&  “ (level < n) ”
  &&  emp
).

Definition p1041_max_saved_entail_wit_2_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) = level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  ((0 = 0) -> (Uncovered ends cs 1 vertex ))
.

Definition p1041_max_saved_entail_wit_2_split_goal_2 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) = level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  (level < n)
.

Definition p1041_max_saved_entail_wit_3_1 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex < (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
  **  (IntArray.full depth n ds )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 = 0) -> (Uncovered ends cs (d + 1 ) vertex )) ”
  &&  “ ((1 = 1) -> ~((Uncovered ends cs (d + 1 ) vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex < (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  TT && emp 
|--
  “ ((1 = 1) -> ~((Uncovered ends cs (d + 1 ) vertex ))) ”
  &&  emp
).

Definition p1041_max_saved_entail_wit_3_1_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex < (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  ((1 = 1) -> ~((Uncovered ends cs (d + 1 ) vertex )))
.

Definition p1041_max_saved_entail_wit_3_2 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : ((Znth d cs 0) > vertex)) (PreH2 : (d < level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n cs )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= 1) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs (d + 1 ) vertex )) ”
  &&  “ ((covered = 1) -> ~((Uncovered ends cs (d + 1 ) vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : ((Znth d cs 0) > vertex)) (PreH2 : (d < level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  TT && emp 
|--
  “ ((covered = 1) -> ~((Uncovered ends cs (d + 1 ) vertex ))) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs (d + 1 ) vertex )) ”
  &&  emp
).

Definition p1041_max_saved_entail_wit_3_2_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : ((Znth d cs 0) > vertex)) (PreH2 : (d < level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  ((covered = 1) -> ~((Uncovered ends cs (d + 1 ) vertex )))
.

Definition p1041_max_saved_entail_wit_3_2_split_goal_2 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : ((Znth d cs 0) > vertex)) (PreH2 : (d < level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  ((covered = 0) -> (Uncovered ends cs (d + 1 ) vertex ))
.

Definition p1041_max_saved_entail_wit_3_3 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex >= (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
  **  (IntArray.full depth n ds )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= 1) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs (d + 1 ) vertex )) ”
  &&  “ ((covered = 1) -> ~((Uncovered ends cs (d + 1 ) vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex >= (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  TT && emp 
|--
  “ ((covered = 1) -> ~((Uncovered ends cs (d + 1 ) vertex ))) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs (d + 1 ) vertex )) ”
  &&  emp
).

Definition p1041_max_saved_entail_wit_3_3_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex >= (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  ((covered = 1) -> ~((Uncovered ends cs (d + 1 ) vertex )))
.

Definition p1041_max_saved_entail_wit_3_3_split_goal_2 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (vertex >= (Znth (Znth d cs 0) ends 0))) (PreH2 : ((Znth d cs 0) <= vertex)) (PreH3 : (d < level)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : (1 <= level)) (PreH7 : (level < n)) (PreH8 : (1 <= vertex)) (PreH9 : (vertex < n)) (PreH10 : ((Znth vertex ds 0) = level)) (PreH11 : (1 <= d)) (PreH12 : (d <= level)) (PreH13 : (0 <= best)) (PreH14 : (best <= (n * (n - level ) ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH16 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH17 : (0 <= covered)) (PreH18 : (covered <= 1)) (PreH19 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH20 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH21 : (PreorderTree ds ends n )) (PreH22 : (BestPrefix ds ends cs n level vertex best )),
  ((covered = 0) -> (Uncovered ends cs (d + 1 ) vertex ))
.

Definition p1041_max_saved_entail_wit_4_1 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) > best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n ((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level <= n) ”
  &&  “ (1 <= (vertex + 1 )) ”
  &&  “ ((vertex + 1 ) <= n) ”
  &&  “ (0 <= (((Znth vertex ends 0) - vertex ) + retval )) ”
  &&  “ ((((Znth vertex ends 0) - vertex ) + retval ) <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level (vertex + 1 ) (((Znth vertex ends 0) - vertex ) + retval ) ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) > best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  TT && emp 
|--
  “ (BestPrefix ds ends cs n level (vertex + 1 ) (((Znth vertex ends 0) - vertex ) + retval ) ) ”
  &&  “ ((((Znth vertex ends 0) - vertex ) + retval ) <= (n * (n - level ) )) ”
  &&  “ (((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) = cs) ”
  &&  emp
).

Definition p1041_max_saved_entail_wit_4_1_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) > best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (BestPrefix ds ends cs n level (vertex + 1 ) (((Znth vertex ends 0) - vertex ) + retval ) )
.

Definition p1041_max_saved_entail_wit_4_1_split_goal_2 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) > best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  ((((Znth vertex ends 0) - vertex ) + retval ) <= (n * (n - level ) ))
.

Definition p1041_max_saved_entail_wit_4_1_split_goal_3 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) > best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) = cs)
.

Definition p1041_max_saved_entail_wit_4_2 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) <= best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n ((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level <= n) ”
  &&  “ (1 <= (vertex + 1 )) ”
  &&  “ ((vertex + 1 ) <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level (vertex + 1 ) best ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) <= best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  TT && emp 
|--
  “ (BestPrefix ds ends cs n level (vertex + 1 ) best ) ”
  &&  “ (((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) = cs) ”
  &&  emp
).

Definition p1041_max_saved_entail_wit_4_2_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) <= best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (BestPrefix ds ends cs n level (vertex + 1 ) best )
.

Definition p1041_max_saved_entail_wit_4_2_split_goal_2 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : ((((Znth vertex ends 0) - vertex ) + retval ) <= best)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH4 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH5 : (covered = 0)) (PreH6 : (d >= level)) (PreH7 : (1 <= n)) (PreH8 : (n <= 300)) (PreH9 : (1 <= level)) (PreH10 : (level < n)) (PreH11 : (1 <= vertex)) (PreH12 : (vertex < n)) (PreH13 : ((Znth vertex ds 0) = level)) (PreH14 : (1 <= d)) (PreH15 : (d <= level)) (PreH16 : (0 <= best)) (PreH17 : (best <= (n * (n - level ) ))) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH19 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH20 : (0 <= covered)) (PreH21 : (covered <= 1)) (PreH22 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH23 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH24 : (PreorderTree ds ends n )) (PreH25 : (BestPrefix ds ends cs n level vertex best )),
  (((@replace_Znth Z) (level) ((Znth level cs 0)) (((@replace_Znth Z) (level) (vertex) (cs)))) = cs)
.

Definition p1041_max_saved_entail_wit_4_3 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered <> 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level <= n) ”
  &&  “ (1 <= (vertex + 1 )) ”
  &&  “ ((vertex + 1 ) <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level (vertex + 1 ) best ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered <> 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  TT && emp 
|--
  “ (BestPrefix ds ends cs n level (vertex + 1 ) best ) ”
  &&  emp
).

Definition p1041_max_saved_entail_wit_4_3_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered <> 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (BestPrefix ds ends cs n level (vertex + 1 ) best )
.

Definition p1041_max_saved_entail_wit_4_4 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) <> level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level <= n) ”
  &&  “ (1 <= (vertex + 1 )) ”
  &&  “ ((vertex + 1 ) <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level (vertex + 1 ) best ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) <> level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  TT && emp 
|--
  “ (BestPrefix ds ends cs n level (vertex + 1 ) best ) ”
  &&  emp
).

Definition p1041_max_saved_entail_wit_4_4_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : ((Znth vertex ds 0) <> level)) (PreH2 : (vertex < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level <= n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex <= n)) (PreH9 : (0 <= best)) (PreH10 : (best <= (n * (n - level ) ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH12 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH13 : (PreorderTree ds ends n )) (PreH14 : (BestPrefix ds ends cs n level vertex best )),
  (BestPrefix ds ends cs n level (vertex + 1 ) best )
.

Definition p1041_max_saved_return_wit_1 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : (vertex >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300)) (PreH4 : (1 <= level)) (PreH5 : (level <= n)) (PreH6 : (1 <= vertex)) (PreH7 : (vertex <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= (n * (n - level ) ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH11 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH12 : (PreorderTree ds ends n )) (PreH13 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ (BestFuture ds ends cs n level best ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : (vertex >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300)) (PreH4 : (1 <= level)) (PreH5 : (level <= n)) (PreH6 : (1 <= vertex)) (PreH7 : (vertex <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= (n * (n - level ) ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH11 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH12 : (PreorderTree ds ends n )) (PreH13 : (BestPrefix ds ends cs n level vertex best )),
  TT && emp 
|--
  “ (BestFuture ds ends cs n level best ) ”
  &&  emp
).

Definition p1041_max_saved_return_wit_1_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : (vertex >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300)) (PreH4 : (1 <= level)) (PreH5 : (level <= n)) (PreH6 : (1 <= vertex)) (PreH7 : (vertex <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= (n * (n - level ) ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH11 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH12 : (PreorderTree ds ends n )) (PreH13 : (BestPrefix ds ends cs n level vertex best )),
  (BestFuture ds ends cs n level best )
.

Definition p1041_max_saved_partial_solve_wit_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (best: Z)  (PreH1 : (vertex < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300)) (PreH4 : (1 <= level)) (PreH5 : (level <= n)) (PreH6 : (1 <= vertex)) (PreH7 : (vertex <= n)) (PreH8 : (0 <= best)) (PreH9 : (best <= (n * (n - level ) ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH11 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH12 : (PreorderTree ds ends n )) (PreH13 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (vertex < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level <= n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (((depth + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex ds 0))
  **  (IntArray.missing_i depth vertex 0 n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
.

Definition p1041_max_saved_partial_solve_wit_2 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (d < level)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300)) (PreH4 : (1 <= level)) (PreH5 : (level < n)) (PreH6 : (1 <= vertex)) (PreH7 : (vertex < n)) (PreH8 : ((Znth vertex ds 0) = level)) (PreH9 : (1 <= d)) (PreH10 : (d <= level)) (PreH11 : (0 <= best)) (PreH12 : (best <= (n * (n - level ) ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH14 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH15 : (0 <= covered)) (PreH16 : (covered <= 1)) (PreH17 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH18 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH19 : (PreorderTree ds ends n )) (PreH20 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (d < level) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= 1) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs d vertex )) ”
  &&  “ ((covered = 1) -> ~((Uncovered ends cs d vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (((cuts + (d * sizeof(INT)))) # Int  |-> (Znth d cs 0))
  **  (IntArray.missing_i cuts d 0 n cs )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
.

Definition p1041_max_saved_partial_solve_wit_3 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : ((Znth d cs 0) <= vertex)) (PreH2 : (d < level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n cs )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
|--
  “ ((Znth d cs 0) <= vertex) ”
  &&  “ (d < level) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= 1) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs d vertex )) ”
  &&  “ ((covered = 1) -> ~((Uncovered ends cs d vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (((subtree_end + ((Znth d cs 0) * sizeof(INT)))) # Int  |-> (Znth (Znth d cs 0) ends 0))
  **  (IntArray.missing_i subtree_end (Znth d cs 0) 0 n ends )
  **  (IntArray.full cuts n cs )
  **  (IntArray.full depth n ds )
.

Definition p1041_max_saved_partial_solve_wit_4 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered = 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (covered = 0) ”
  &&  “ (d >= level) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= 1) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs d vertex )) ”
  &&  “ ((covered = 1) -> ~((Uncovered ends cs d vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (((cuts + (level * sizeof(INT)))) # Int  |-> (Znth level cs 0))
  **  (IntArray.missing_i cuts level 0 n cs )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
.

Definition p1041_max_saved_partial_solve_wit_5 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered = 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n cs )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
|--
  “ (covered = 0) ”
  &&  “ (d >= level) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= 1) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs d vertex )) ”
  &&  “ ((covered = 1) -> ~((Uncovered ends cs d vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (((cuts + (level * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cuts level 0 n cs )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
.

Definition p1041_max_saved_partial_solve_wit_6 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered = 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
|--
  “ (covered = 0) ”
  &&  “ (d >= level) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= 1) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs d vertex )) ”
  &&  “ ((covered = 1) -> ~((Uncovered ends cs d vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (((subtree_end + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex ends 0))
  **  (IntArray.missing_i subtree_end vertex 0 n ends )
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  (IntArray.full depth n ds )
.

Definition p1041_max_saved_partial_solve_wit_7_pure :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered = 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  ((( &( "saved" ) )) # Int  |-> ((Znth vertex ends 0) - vertex ))
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  ((( &( "previous" ) )) # Int  |-> (Znth level cs 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
|--
  “ forall (j : Z), (((1 <= j) /\ (j < (level + 1 ))) -> (((1 <= (Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0)) /\ ((Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0) < n)) /\ ((Znth (Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0) ds 0) = j))) ”
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered <= INT_MAX)) (PreH2 : (best <= INT_MAX)) (PreH3 : (vertex <= INT_MAX)) (PreH4 : (level <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth level cs 0) <= INT_MAX)) (PreH7 : (((Znth vertex ends 0) - vertex ) <= INT_MAX)) (PreH8 : (covered >= INT_MIN)) (PreH9 : (best >= INT_MIN)) (PreH10 : (vertex >= INT_MIN)) (PreH11 : (level >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : ((Znth level cs 0) >= INT_MIN)) (PreH14 : (((Znth vertex ends 0) - vertex ) >= INT_MIN)) (PreH15 : (covered = 0)) (PreH16 : (d >= level)) (PreH17 : (1 <= n)) (PreH18 : (n <= 300)) (PreH19 : (1 <= level)) (PreH20 : (level < n)) (PreH21 : (1 <= vertex)) (PreH22 : (vertex < n)) (PreH23 : ((Znth vertex ds 0) = level)) (PreH24 : (1 <= d)) (PreH25 : (d <= level)) (PreH26 : (0 <= best)) (PreH27 : (best <= (n * (n - level ) ))) (PreH28 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH29 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH30 : (0 <= covered)) (PreH31 : (covered <= 1)) (PreH32 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH33 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH34 : (PreorderTree ds ends n )) (PreH35 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  ((( &( "saved" ) )) # Int  |-> ((Znth vertex ends 0) - vertex ))
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  ((( &( "previous" ) )) # Int  |-> (Znth level cs 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
|--
  “ forall (j : Z), (((1 <= j) /\ (j < (level + 1 ))) -> (((1 <= (Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0)) /\ ((Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0) < n)) /\ ((Znth (Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0) ds 0) = j))) ”
).

Definition p1041_max_saved_partial_solve_wit_7_pure_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered <= INT_MAX)) (PreH2 : (best <= INT_MAX)) (PreH3 : (vertex <= INT_MAX)) (PreH4 : (level <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((Znth level cs 0) <= INT_MAX)) (PreH7 : (((Znth vertex ends 0) - vertex ) <= INT_MAX)) (PreH8 : (covered >= INT_MIN)) (PreH9 : (best >= INT_MIN)) (PreH10 : (vertex >= INT_MIN)) (PreH11 : (level >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : ((Znth level cs 0) >= INT_MIN)) (PreH14 : (((Znth vertex ends 0) - vertex ) >= INT_MIN)) (PreH15 : (covered = 0)) (PreH16 : (d >= level)) (PreH17 : (1 <= n)) (PreH18 : (n <= 300)) (PreH19 : (1 <= level)) (PreH20 : (level < n)) (PreH21 : (1 <= vertex)) (PreH22 : (vertex < n)) (PreH23 : ((Znth vertex ds 0) = level)) (PreH24 : (1 <= d)) (PreH25 : (d <= level)) (PreH26 : (0 <= best)) (PreH27 : (best <= (n * (n - level ) ))) (PreH28 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH29 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH30 : (0 <= covered)) (PreH31 : (covered <= 1)) (PreH32 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH33 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH34 : (PreorderTree ds ends n )) (PreH35 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  ((( &( "saved" ) )) # Int  |-> ((Znth vertex ends 0) - vertex ))
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  ((( &( "previous" ) )) # Int  |-> (Znth level cs 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  (IntArray.full depth n ds )
|--
  “ forall (j : Z), (((1 <= j) /\ (j < (level + 1 ))) -> (((1 <= (Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0)) /\ ((Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0) < n)) /\ ((Znth (Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0) ds 0) = j))) ”
.

Definition p1041_max_saved_partial_solve_wit_7_aux :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z)  (PreH1 : (covered = 0)) (PreH2 : (d >= level)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : (1 <= level)) (PreH6 : (level < n)) (PreH7 : (1 <= vertex)) (PreH8 : (vertex < n)) (PreH9 : ((Znth vertex ds 0) = level)) (PreH10 : (1 <= d)) (PreH11 : (d <= level)) (PreH12 : (0 <= best)) (PreH13 : (best <= (n * (n - level ) ))) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH15 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH16 : (0 <= covered)) (PreH17 : (covered <= 1)) (PreH18 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH19 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH20 : (PreorderTree ds ends n )) (PreH21 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  (IntArray.full depth n ds )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= (level + 1 )) ”
  &&  “ ((level + 1 ) <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < (level + 1 ))) -> (((1 <= (Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0)) /\ ((Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0) < n)) /\ ((Znth (Znth j ((@replace_Znth Z) (level) (vertex) (cs)) 0) ds 0) = j))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (covered = 0) ”
  &&  “ (d >= level) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= 1) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs d vertex )) ”
  &&  “ ((covered = 1) -> ~((Uncovered ends cs d vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
.

Definition p1041_max_saved_partial_solve_wit_7 := p1041_max_saved_partial_solve_wit_7_pure -> p1041_max_saved_partial_solve_wit_7_aux.

Definition p1041_max_saved_partial_solve_wit_8 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (level: Z) (vertex: Z) (d: Z) (best: Z) (covered: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= (n * (n - (level + 1 ) ) ))) (PreH3 : (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval )) (PreH4 : (covered = 0)) (PreH5 : (d >= level)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300)) (PreH8 : (1 <= level)) (PreH9 : (level < n)) (PreH10 : (1 <= vertex)) (PreH11 : (vertex < n)) (PreH12 : ((Znth vertex ds 0) = level)) (PreH13 : (1 <= d)) (PreH14 : (d <= level)) (PreH15 : (0 <= best)) (PreH16 : (best <= (n * (n - level ) ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH18 : forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j)))) (PreH19 : (0 <= covered)) (PreH20 : (covered <= 1)) (PreH21 : ((covered = 0) -> (Uncovered ends cs d vertex ))) (PreH22 : ((covered = 1) -> ~((Uncovered ends cs d vertex )))) (PreH23 : (PreorderTree ds ends n )) (PreH24 : (BestPrefix ds ends cs n level vertex best )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n ((@replace_Znth Z) (level) (vertex) (cs)) )
|--
  “ (0 <= retval) ”
  &&  “ (retval <= (n * (n - (level + 1 ) ) )) ”
  &&  “ (BestFuture ds ends ((@replace_Znth Z) (level) (vertex) (cs)) n (level + 1 ) retval ) ”
  &&  “ (covered = 0) ”
  &&  “ (d >= level) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= level) ”
  &&  “ (level < n) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex < n) ”
  &&  “ ((Znth vertex ds 0) = level) ”
  &&  “ (1 <= d) ”
  &&  “ (d <= level) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (n * (n - level ) )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < level)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= 1) ”
  &&  “ ((covered = 0) -> (Uncovered ends cs d vertex )) ”
  &&  “ ((covered = 1) -> ~((Uncovered ends cs d vertex ))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (BestPrefix ds ends cs n level vertex best ) ”
  &&  (((cuts + (level * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cuts level 0 n ((@replace_Znth Z) (level) (vertex) (cs)) )
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
.

(*----- Function P1041 -----*)

Definition P1041_safety_wit_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= (n * (n - 1 ) ))) (PreH3 : (BestFuture ds ends cs n 1 retval )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : ((Znth 0 ds 0) = 0)) (PreH7 : ((Znth 0 ends 0) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH9 : (PreorderTree ds ends n )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
  **  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n - retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - retval )) ”
.

Definition P1041_safety_wit_2 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 300)) (PreH3 : ((Znth 0 ds 0) = 0)) (PreH4 : ((Znth 0 ends 0) = n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH6 : (PreorderTree ds ends n )),
  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1041_return_wit_1 :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= (n * (n - 1 ) ))) (PreH3 : (BestFuture ds ends cs n 1 retval )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : ((Znth 0 ds 0) = 0)) (PreH7 : ((Znth 0 ends 0) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH9 : (PreorderTree ds ends n )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (MinimumInfectedCount ds ends n (n - retval ) ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= (n * (n - 1 ) ))) (PreH3 : (BestFuture ds ends cs n 1 retval )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : ((Znth 0 ds 0) = 0)) (PreH7 : ((Znth 0 ends 0) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH9 : (PreorderTree ds ends n )),
  TT && emp 
|--
  “ (MinimumInfectedCount ds ends n (n - retval ) ) ”
  &&  emp
).

Definition P1041_return_wit_1_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (n: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= (n * (n - 1 ) ))) (PreH3 : (BestFuture ds ends cs n 1 retval )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300)) (PreH6 : ((Znth 0 ds 0) = 0)) (PreH7 : ((Znth 0 ends 0) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH9 : (PreorderTree ds ends n )),
  (MinimumInfectedCount ds ends n (n - retval ) )
.

Definition P1041_partial_solve_wit_1_pure :=
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 300)) (PreH3 : ((Znth 0 ds 0) = 0)) (PreH4 : ((Znth 0 ends 0) = n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH6 : (PreorderTree ds ends n )),
  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ forall (j : Z), (((1 <= j) /\ (j < 1)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
) \/
(
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : ((Znth 0 ds 0) = 0)) (PreH6 : ((Znth 0 ends 0) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH8 : (PreorderTree ds ends n )),
  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ forall (j : Z), (((1 <= j) /\ (j < 1)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
).

Definition P1041_partial_solve_wit_1_pure_split_goal_1 :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300)) (PreH5 : ((Znth 0 ds 0) = 0)) (PreH6 : ((Znth 0 ends 0) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH8 : (PreorderTree ds ends n )),
  ((( &( "depth" ) )) # Ptr  |-> depth)
  **  ((( &( "subtree_end" ) )) # Ptr  |-> subtree_end)
  **  ((( &( "cuts" ) )) # Ptr  |-> cuts)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ forall (j : Z), (((1 <= j) /\ (j < 1)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
.

Definition P1041_partial_solve_wit_1_aux :=
forall (ds: (@list Z)) (ends: (@list Z)) (cs: (@list Z)) (depth: Z) (subtree_end: Z) (cuts: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 300)) (PreH3 : ((Znth 0 ds 0) = 0)) (PreH4 : ((Znth 0 ends 0) = n)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n)))) (PreH6 : (PreorderTree ds ends n )),
  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
|--
  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ forall (j : Z), (((1 <= j) /\ (j < 1)) -> (((1 <= (Znth j cs 0)) /\ ((Znth j cs 0) < n)) /\ ((Znth (Znth j cs 0) ds 0) = j))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300) ”
  &&  “ ((Znth 0 ds 0) = 0) ”
  &&  “ ((Znth 0 ends 0) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((0 <= (Znth i ds 0)) /\ ((Znth i ds 0) < n)) /\ (i < (Znth i ends 0))) /\ ((Znth i ends 0) <= n))) ”
  &&  “ (PreorderTree ds ends n ) ”
  &&  (IntArray.full depth n ds )
  **  (IntArray.full subtree_end n ends )
  **  (IntArray.full cuts n cs )
.

Definition P1041_partial_solve_wit_1 := P1041_partial_solve_wit_1_pure -> P1041_partial_solve_wit_1_aux.

Module Type VC_Correct.


Axiom proof_of_p1041_max_saved_safety_wit_1 : p1041_max_saved_safety_wit_1.
Axiom proof_of_p1041_max_saved_safety_wit_2 : p1041_max_saved_safety_wit_2.
Axiom proof_of_p1041_max_saved_safety_wit_3 : p1041_max_saved_safety_wit_3.
Axiom proof_of_p1041_max_saved_safety_wit_4 : p1041_max_saved_safety_wit_4.
Axiom proof_of_p1041_max_saved_safety_wit_5 : p1041_max_saved_safety_wit_5.
Axiom proof_of_p1041_max_saved_safety_wit_6 : p1041_max_saved_safety_wit_6.
Axiom proof_of_p1041_max_saved_safety_wit_7 : p1041_max_saved_safety_wit_7.
Axiom proof_of_p1041_max_saved_safety_wit_8 : p1041_max_saved_safety_wit_8.
Axiom proof_of_p1041_max_saved_safety_wit_9 : p1041_max_saved_safety_wit_9.
Axiom proof_of_p1041_max_saved_safety_wit_10 : p1041_max_saved_safety_wit_10.
Axiom proof_of_p1041_max_saved_safety_wit_11 : p1041_max_saved_safety_wit_11.
Axiom proof_of_p1041_max_saved_safety_wit_12 : p1041_max_saved_safety_wit_12.
Axiom proof_of_p1041_max_saved_safety_wit_13 : p1041_max_saved_safety_wit_13.
Axiom proof_of_p1041_max_saved_safety_wit_14 : p1041_max_saved_safety_wit_14.
Axiom proof_of_p1041_max_saved_safety_wit_15 : p1041_max_saved_safety_wit_15.
Axiom proof_of_p1041_max_saved_safety_wit_16 : p1041_max_saved_safety_wit_16.
Axiom proof_of_p1041_max_saved_safety_wit_17 : p1041_max_saved_safety_wit_17.
Axiom proof_of_p1041_max_saved_safety_wit_18 : p1041_max_saved_safety_wit_18.
Axiom proof_of_p1041_max_saved_safety_wit_19 : p1041_max_saved_safety_wit_19.
Axiom proof_of_p1041_max_saved_safety_wit_20 : p1041_max_saved_safety_wit_20.
Axiom proof_of_p1041_max_saved_safety_wit_21 : p1041_max_saved_safety_wit_21.
Axiom proof_of_p1041_max_saved_safety_wit_22 : p1041_max_saved_safety_wit_22.
Axiom proof_of_p1041_max_saved_safety_wit_23 : p1041_max_saved_safety_wit_23.
Axiom proof_of_p1041_max_saved_entail_wit_1 : p1041_max_saved_entail_wit_1.
Axiom proof_of_p1041_max_saved_entail_wit_2 : p1041_max_saved_entail_wit_2.
Axiom proof_of_p1041_max_saved_entail_wit_3_1 : p1041_max_saved_entail_wit_3_1.
Axiom proof_of_p1041_max_saved_entail_wit_3_2 : p1041_max_saved_entail_wit_3_2.
Axiom proof_of_p1041_max_saved_entail_wit_3_3 : p1041_max_saved_entail_wit_3_3.
Axiom proof_of_p1041_max_saved_entail_wit_4_1 : p1041_max_saved_entail_wit_4_1.
Axiom proof_of_p1041_max_saved_entail_wit_4_2 : p1041_max_saved_entail_wit_4_2.
Axiom proof_of_p1041_max_saved_entail_wit_4_3 : p1041_max_saved_entail_wit_4_3.
Axiom proof_of_p1041_max_saved_entail_wit_4_4 : p1041_max_saved_entail_wit_4_4.
Axiom proof_of_p1041_max_saved_return_wit_1 : p1041_max_saved_return_wit_1.
Axiom proof_of_p1041_max_saved_partial_solve_wit_1 : p1041_max_saved_partial_solve_wit_1.
Axiom proof_of_p1041_max_saved_partial_solve_wit_2 : p1041_max_saved_partial_solve_wit_2.
Axiom proof_of_p1041_max_saved_partial_solve_wit_3 : p1041_max_saved_partial_solve_wit_3.
Axiom proof_of_p1041_max_saved_partial_solve_wit_4 : p1041_max_saved_partial_solve_wit_4.
Axiom proof_of_p1041_max_saved_partial_solve_wit_5 : p1041_max_saved_partial_solve_wit_5.
Axiom proof_of_p1041_max_saved_partial_solve_wit_6 : p1041_max_saved_partial_solve_wit_6.
Axiom proof_of_p1041_max_saved_partial_solve_wit_7_pure : p1041_max_saved_partial_solve_wit_7_pure.
Axiom proof_of_p1041_max_saved_partial_solve_wit_7 : p1041_max_saved_partial_solve_wit_7.
Axiom proof_of_p1041_max_saved_partial_solve_wit_8 : p1041_max_saved_partial_solve_wit_8.
Axiom proof_of_P1041_safety_wit_1 : P1041_safety_wit_1.
Axiom proof_of_P1041_safety_wit_2 : P1041_safety_wit_2.
Axiom proof_of_P1041_return_wit_1 : P1041_return_wit_1.
Axiom proof_of_P1041_partial_solve_wit_1_pure : P1041_partial_solve_wit_1_pure.
Axiom proof_of_P1041_partial_solve_wit_1 : P1041_partial_solve_wit_1.

End VC_Correct.
