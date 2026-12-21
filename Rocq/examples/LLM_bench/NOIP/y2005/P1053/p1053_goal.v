From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1053 Require Import p1053_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1053 Require Import p1053_c_program_spec.
Import p1053_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1053.p1053_lib.
Local Open Scope sac_scope.

(*----- Function min_reseating_cost -----*)

Definition min_reseating_cost_safety_wit_1 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z)  (PreH1 : (3 <= count)) (PreH2 : (count <= 50000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.undef_full seen count )
  **  (IntArray.undef_full clockwise count )
  **  (IntArray.undef_full counterclockwise count )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_2 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg seen i count )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg clockwise i count )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_3 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg clockwise i count )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_4 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray.seg clockwise 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg clockwise (i + 1 ) count )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_5 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray.seg counterclockwise 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg counterclockwise (i + 1 ) count )
  **  (IntArray.seg clockwise 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg clockwise (i + 1 ) count )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray2.full neighbors count 2 rows )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition min_reseating_cost_safety_wit_6 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray.seg counterclockwise 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg counterclockwise (i + 1 ) count )
  **  (IntArray.seg clockwise 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg clockwise (i + 1 ) count )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray2.full neighbors count 2 rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_7 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  ((( &( "previous" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg seen i count )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg clockwise i count )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_8 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i >= count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  ((( &( "previous" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg seen i count )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg clockwise i count )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_9 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  ((( &( "current" ) )) # Int  |->_)
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "previous" ) )) # Int  |-> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_10 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "previous" ) )) # Int  |-> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_11 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "previous" ) )) # Int  |-> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_12 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (position < count)) (PreH2 : (0 <= position)) (PreH3 : (position <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)) (PreH6 : (0 <= best)) (PreH7 : (best <= position)) (PreH8 : (((@Zlength Z) (path)) = position)) (PreH9 : (CyclePrefix rows count path previous current )) (PreH10 : (ReseatingTallies count path visited forward backward best )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_13 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current < count)) (PreH2 : (current >= 0)) (PreH3 : (position < count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full seen count visited )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_14 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : ((Znth current visited 0) <> 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full seen count visited )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition min_reseating_cost_safety_wit_15 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current < 0)) (PreH2 : (position < count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition min_reseating_cost_safety_wit_16 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current >= count)) (PreH2 : (current >= 0)) (PreH3 : (position < count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition min_reseating_cost_safety_wit_17 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current >= count)) (PreH2 : (current >= 0)) (PreH3 : (position < count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_18 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current < 0)) (PreH2 : (position < count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_19 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : ((Znth current visited 0) <> 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full seen count visited )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_20 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : ((Znth current visited 0) = 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full seen count visited )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_21 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : ((Znth current visited 0) = 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "left" ) )) # Int  |->_)
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_22 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth current visited 0) = 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "right" ) )) # Int  |->_)
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_23 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH2 : ((Znth current visited 0) = 0)) (PreH3 : (current < count)) (PreH4 : (current >= 0)) (PreH5 : (position < count)) (PreH6 : (0 <= position)) (PreH7 : (position <= count)) (PreH8 : (3 <= count)) (PreH9 : (count <= 50000)) (PreH10 : (0 <= best)) (PreH11 : (best <= position)) (PreH12 : (((@Zlength Z) (path)) = position)) (PreH13 : (CyclePrefix rows count path previous current )) (PreH14 : (ReseatingTallies count path visited forward backward best )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition min_reseating_cost_safety_wit_24 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH2 : ((Znth current visited 0) = 0)) (PreH3 : (current < count)) (PreH4 : (current >= 0)) (PreH5 : (position < count)) (PreH6 : (0 <= position)) (PreH7 : (position <= count)) (PreH8 : (3 <= count)) (PreH9 : (count <= 50000)) (PreH10 : (0 <= best)) (PreH11 : (best <= position)) (PreH12 : (((@Zlength Z) (path)) = position)) (PreH13 : (CyclePrefix rows count path previous current )) (PreH14 : (ReseatingTallies count path visited forward backward best )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_25 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "next" ) )) # Int  |->_)
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition min_reseating_cost_safety_wit_26 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "next" ) )) # Int  |->_)
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_27 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH3 : ((Znth current visited 0) = 0)) (PreH4 : (current < count)) (PreH5 : (current >= 0)) (PreH6 : (position < count)) (PreH7 : (0 <= position)) (PreH8 : (position <= count)) (PreH9 : (3 <= count)) (PreH10 : (count <= 50000)) (PreH11 : (0 <= best)) (PreH12 : (best <= position)) (PreH13 : (((@Zlength Z) (path)) = position)) (PreH14 : (CyclePrefix rows count path previous current )) (PreH15 : (ReseatingTallies count path visited forward backward best )) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current - position )) ”
.

Definition min_reseating_cost_safety_wit_28 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current - position )) ”
.

Definition min_reseating_cost_safety_wit_29 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH3 : ((Znth current visited 0) = 0)) (PreH4 : (current < count)) (PreH5 : (current >= 0)) (PreH6 : (position < count)) (PreH7 : (0 <= position)) (PreH8 : (position <= count)) (PreH9 : (3 <= count)) (PreH10 : (count <= 50000)) (PreH11 : (0 <= best)) (PreH12 : (best <= position)) (PreH13 : (((@Zlength Z) (path)) = position)) (PreH14 : (CyclePrefix rows count path previous current )) (PreH15 : (ReseatingTallies count path visited forward backward best )) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_30 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_31 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current - position ) + count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current - position ) + count )) ”
.

Definition min_reseating_cost_safety_wit_32 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current - position ) + count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current - position ) + count )) ”
.

Definition min_reseating_cost_safety_wit_33 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  ((( &( "shift" ) )) # Int  |-> ((current - position ) + count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((Znth ((current - position ) + count ) forward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current - position ) + count ) forward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_34 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  ((( &( "shift" ) )) # Int  |-> ((current - position ) + count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_35 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  ((( &( "shift" ) )) # Int  |-> ((current - position ) + count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((Znth ((current - position ) + count ) forward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current - position ) + count ) forward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_36 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  ((( &( "shift" ) )) # Int  |-> ((current - position ) + count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_37 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((Znth (current - position ) forward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current - position ) forward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_38 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_39 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((Znth (current - position ) forward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current - position ) forward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_40 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_41 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH2 : ((current - position ) < 0)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current - position ) + count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current + position )) ”
.

Definition min_reseating_cost_safety_wit_42 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH2 : ((current - position ) < 0)) (PreH3 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current - position ) + count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current + position )) ”
.

Definition min_reseating_cost_safety_wit_43 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH2 : ((current - position ) >= 0)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current + position )) ”
.

Definition min_reseating_cost_safety_wit_44 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH2 : ((current - position ) >= 0)) (PreH3 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current + position )) ”
.

Definition min_reseating_cost_safety_wit_45 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH2 : ((current - position ) < 0)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current - position ) + count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current + position )) ”
.

Definition min_reseating_cost_safety_wit_46 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH2 : ((current - position ) < 0)) (PreH3 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current - position ) + count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current + position )) ”
.

Definition min_reseating_cost_safety_wit_47 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH2 : ((current - position ) >= 0)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current + position )) ”
.

Definition min_reseating_cost_safety_wit_48 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH2 : ((current - position ) >= 0)) (PreH3 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current - position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (current + position )) ”
.

Definition min_reseating_cost_safety_wit_49 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current + position ) - count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current + position ) - count )) ”
.

Definition min_reseating_cost_safety_wit_50 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current + position ) - count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current + position ) - count )) ”
.

Definition min_reseating_cost_safety_wit_51 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current + position ) - count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current + position ) - count )) ”
.

Definition min_reseating_cost_safety_wit_52 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current + position ) - count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current + position ) - count )) ”
.

Definition min_reseating_cost_safety_wit_53 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current + position ) - count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current + position ) - count )) ”
.

Definition min_reseating_cost_safety_wit_54 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current + position ) - count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current + position ) - count )) ”
.

Definition min_reseating_cost_safety_wit_55 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current + position ) - count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current + position ) - count )) ”
.

Definition min_reseating_cost_safety_wit_56 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full counterclockwise count backward )
|--
  “ (((current + position ) - count ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((current + position ) - count )) ”
.

Definition min_reseating_cost_safety_wit_57 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth ((current + position ) - count ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current + position ) - count ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_58 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_59 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth ((current + position ) - count ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current + position ) - count ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_60 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_61 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth ((current + position ) - count ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current + position ) - count ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_62 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_63 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth ((current + position ) - count ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current + position ) - count ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_64 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_65 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth ((current + position ) - count ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current + position ) - count ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_66 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_67 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth ((current + position ) - count ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current + position ) - count ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_68 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_69 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth ((current + position ) - count ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current + position ) - count ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_70 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_71 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth ((current + position ) - count ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((current + position ) - count ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_72 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> ((current + position ) - count ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_73 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth (current + position ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current + position ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_74 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_75 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth (current + position ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current + position ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_76 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_77 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth (current + position ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current + position ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_78 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_79 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth (current + position ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current + position ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_80 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_81 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth (current + position ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current + position ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_82 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_83 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth (current + position ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current + position ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_84 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_85 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth (current + position ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current + position ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_86 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_87 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (((Znth (current + position ) backward 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (current + position ) backward 0) + 1 )) ”
.

Definition min_reseating_cost_safety_wit_88 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  ((( &( "shift" ) )) # Int  |-> (current + position ))
  **  ((( &( "next" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "right" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "left" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_89 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_90 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_91 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_92 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_93 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_94 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_95 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_96 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_97 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_98 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_99 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_100 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_101 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_102 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_103 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_104 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_105 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_106 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_107 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_108 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_109 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_110 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_111 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_112 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_113 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_114 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_115 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_116 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_117 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_118 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_119 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_120 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_121 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_122 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_123 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_124 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_125 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_126 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_127 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_128 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_129 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_130 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_131 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_132 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_133 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_134 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_135 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_136 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_137 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_138 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_139 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_140 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_141 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_142 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_143 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_144 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_145 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_146 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_147 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_148 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_149 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_150 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_151 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition min_reseating_cost_safety_wit_152 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  ((( &( "previous" ) )) # Int  |-> current)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_153 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (position >= count)) (PreH2 : (0 <= position)) (PreH3 : (position <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)) (PreH6 : (0 <= best)) (PreH7 : (best <= position)) (PreH8 : (((@Zlength Z) (path)) = position)) (PreH9 : (CyclePrefix rows count path previous current )) (PreH10 : (ReseatingTallies count path visited forward backward best )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_154 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current = 0)) (PreH2 : (position >= count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_reseating_cost_safety_wit_155 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current = 0)) (PreH2 : (position >= count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_156 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (previous <> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))) (PreH2 : (current = 0)) (PreH3 : (position >= count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition min_reseating_cost_safety_wit_157 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current <> 0)) (PreH2 : (position >= count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition min_reseating_cost_safety_wit_158 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current <> 0)) (PreH2 : (position >= count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_159 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (previous <> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))) (PreH2 : (current = 0)) (PreH3 : (position >= count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_reseating_cost_safety_wit_160 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (previous = ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))) (PreH2 : (current = 0)) (PreH3 : (position >= count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "neighbors" ) )) # Ptr  |-> neighbors)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "clockwise" ) )) # Ptr  |-> clockwise)
  **  ((( &( "counterclockwise" ) )) # Ptr  |-> counterclockwise)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "previous" ) )) # Int  |-> previous)
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((count - best ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count - best )) ”
.

Definition min_reseating_cost_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z)  (PreH1 : (3 <= count)) (PreH2 : (count <= 50000)),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.undef_full seen count )
  **  (IntArray.undef_full clockwise count )
  **  (IntArray.undef_full counterclockwise count )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg seen 0 0 ((@repeat_Z Z) (0) (0)) )
  **  (IntArray.undef_seg seen 0 count )
  **  (IntArray.seg clockwise 0 0 ((@repeat_Z Z) (0) (0)) )
  **  (IntArray.undef_seg clockwise 0 count )
  **  (IntArray.seg counterclockwise 0 0 ((@repeat_Z Z) (0) (0)) )
  **  (IntArray.undef_seg counterclockwise 0 count )
) \/
(
forall (count: Z)  (PreH1 : (3 <= count)) (PreH2 : (count <= 50000)),
  TT && emp 
|--
  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_1_split_goal_1 :=
forall (count: Z)  (PreH1 : (3 <= count)) (PreH2 : (count <= 50000)),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition min_reseating_cost_entail_wit_1_split_goal_2 :=
forall (count: Z)  (PreH1 : (3 <= count)) (PreH2 : (count <= 50000)),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition min_reseating_cost_entail_wit_1_split_goal_3 :=
forall (count: Z)  (PreH1 : (3 <= count)) (PreH2 : (count <= 50000)),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition min_reseating_cost_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray.seg counterclockwise 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg counterclockwise (i + 1 ) count )
  **  (IntArray.seg clockwise 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg clockwise (i + 1 ) count )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  (IntArray2.full neighbors count 2 rows )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg seen 0 (i + 1 ) ((@repeat_Z Z) (0) ((i + 1 ))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  (IntArray.seg clockwise 0 (i + 1 ) ((@repeat_Z Z) (0) ((i + 1 ))) )
  **  (IntArray.undef_seg clockwise (i + 1 ) count )
  **  (IntArray.seg counterclockwise 0 (i + 1 ) ((@repeat_Z Z) (0) ((i + 1 ))) )
  **  (IntArray.undef_seg counterclockwise (i + 1 ) count )
) \/
(
forall (count: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 )))) ”
  &&  “ (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 )))) ”
  &&  “ (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_2_split_goal_1 :=
forall (count: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 ))))
.

Definition min_reseating_cost_entail_wit_2_split_goal_2 :=
forall (count: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 ))))
.

Definition min_reseating_cost_entail_wit_2_split_goal_3 :=
forall (count: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 ))))
.

Definition min_reseating_cost_entail_wit_3 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
|--
  EX (path: (@list Z))  (visited: (@list Z))  (forward: (@list Z))  (backward: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (((@Zlength Z) (path)) = 0) ”
  &&  “ (CyclePrefix rows count path ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)) 0 ) ”
  &&  “ (ReseatingTallies count path visited forward backward 0 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= 0)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= 0))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  TT && emp 
|--
  EX (path: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (((@Zlength Z) (path)) = 0) ”
  &&  “ (CyclePrefix rows count path ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)) 0 ) ”
  &&  “ (ReseatingTallies count path ((@repeat_Z Z) (0) (i)) ((@repeat_Z Z) (0) (i)) ((@repeat_Z Z) (0) (i)) 0 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@repeat_Z Z) (0) (i)) 0)) /\ ((Znth j ((@repeat_Z Z) (0) (i)) 0) <= 0)) /\ (0 <= (Znth j ((@repeat_Z Z) (0) (i)) 0))) /\ ((Znth j ((@repeat_Z Z) (0) (i)) 0) <= 0))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_1 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_2 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_3 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_4 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_5 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_6 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_7 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_8 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current + ((@Zlength Z) (path)) ) - count ) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_9 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_10 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_11 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_12 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_13 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_14 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_15 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_16 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0)) ”
  &&  “ ((Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current + ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_17 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_18 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_19 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_20 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) (Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_21 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (best <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_22 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (best <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_23 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (best <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_24 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (best <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) (((current + ((@Zlength Z) (path)) ) - count )) (((Znth ((current + ((@Zlength Z) (path)) ) - count ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_25 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_26 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth ((current - ((@Zlength Z) (path)) ) + count ) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_27 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_28 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (0 <= (Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) (Znth (current - ((@Zlength Z) (path)) ) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_29 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (best <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_30 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (best <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) (((current - ((@Zlength Z) (path)) ) + count )) (((Znth ((current - ((@Zlength Z) (path)) ) + count ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_31 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (best <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_entail_wit_4_32 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  EX (path_2: (@list Z))  (visited_2: (@list Z))  (forward_2: (@list Z))  (backward_2: (@list Z)) ,
  “ (0 <= (position + 1 )) ”
  &&  “ ((position + 1 ) <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= (position + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (position + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 visited_2 forward_2 backward_2 best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward_2 0)) /\ ((Znth j forward_2 0) <= (position + 1 ))) /\ (0 <= (Znth j backward_2 0))) /\ ((Znth j backward_2 0) <= (position + 1 )))) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited_2 )
  **  (IntArray.full clockwise count forward_2 )
  **  (IntArray.full counterclockwise count backward_2 )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) <= best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  EX (path_2: (@list Z)) ,
  “ (0 <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ ((((@Zlength Z) (path)) + 1 ) <= count) ”
  &&  “ (best <= (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (((@Zlength Z) (path_2)) = (((@Zlength Z) (path)) + 1 )) ”
  &&  “ (CyclePrefix rows count path_2 current ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) ) ”
  &&  “ (ReseatingTallies count path_2 ((@replace_Znth Z) (current) (1) (visited)) ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0)) /\ ((Znth j ((@replace_Znth Z) ((current - ((@Zlength Z) (path)) )) (((Znth (current - ((@Zlength Z) (path)) ) forward 0) + 1 )) (forward)) 0) <= (((@Zlength Z) (path)) + 1 ))) /\ (0 <= (Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0))) /\ ((Znth j ((@replace_Znth Z) ((current + ((@Zlength Z) (path)) )) (((Znth (current + ((@Zlength Z) (path)) ) backward 0) + 1 )) (backward)) 0) <= (((@Zlength Z) (path)) + 1 )))) ”
  &&  emp
).

Definition min_reseating_cost_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (previous = ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))) (PreH2 : (current = 0)) (PreH3 : (position >= count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  EX (seen_after: (@list Z))  (forward_after: (@list Z))  (backward_after: (@list Z)) ,
  “ (MinReseatingCost rows count (count - best ) ) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count seen_after )
  **  (IntArray.full clockwise count forward_after )
  **  (IntArray.full counterclockwise count backward_after )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (previous = ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))) (PreH2 : (current = 0)) (PreH3 : (position >= count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  “ (MinReseatingCost rows count (count - best ) ) ”
  &&  emp
).

Definition min_reseating_cost_return_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (previous = ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))) (PreH2 : (current = 0)) (PreH3 : (position >= count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (MinReseatingCost rows count (count - best ) )
.

Definition min_reseating_cost_return_wit_2 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current <> 0)) (PreH2 : (position >= count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  EX (seen_after: (@list Z))  (forward_after: (@list Z))  (backward_after: (@list Z)) ,
  “ (MinReseatingCost rows count (-1) ) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count seen_after )
  **  (IntArray.full clockwise count forward_after )
  **  (IntArray.full counterclockwise count backward_after )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current <> 0)) (PreH2 : (position >= count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  “ (MinReseatingCost rows count (-1) ) ”
  &&  emp
).

Definition min_reseating_cost_return_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current <> 0)) (PreH2 : (position >= count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (MinReseatingCost rows count (-1) )
.

Definition min_reseating_cost_return_wit_3 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (previous <> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))) (PreH2 : (current = 0)) (PreH3 : (position >= count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  EX (seen_after: (@list Z))  (forward_after: (@list Z))  (backward_after: (@list Z)) ,
  “ (MinReseatingCost rows count (-1) ) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count seen_after )
  **  (IntArray.full clockwise count forward_after )
  **  (IntArray.full counterclockwise count backward_after )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (previous <> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))) (PreH2 : (current = 0)) (PreH3 : (position >= count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  “ (MinReseatingCost rows count (-1) ) ”
  &&  emp
).

Definition min_reseating_cost_return_wit_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (previous <> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))) (PreH2 : (current = 0)) (PreH3 : (position >= count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (MinReseatingCost rows count (-1) )
.

Definition min_reseating_cost_return_wit_4 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  EX (seen_after: (@list Z))  (forward_after: (@list Z))  (backward_after: (@list Z)) ,
  “ (MinReseatingCost rows count (-1) ) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count seen_after )
  **  (IntArray.full clockwise count forward_after )
  **  (IntArray.full counterclockwise count backward_after )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  “ (MinReseatingCost rows count (-1) ) ”
  &&  emp
).

Definition min_reseating_cost_return_wit_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (MinReseatingCost rows count (-1) )
.

Definition min_reseating_cost_return_wit_5 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH2 : ((Znth current visited 0) = 0)) (PreH3 : (current < count)) (PreH4 : (current >= 0)) (PreH5 : (position < count)) (PreH6 : (0 <= position)) (PreH7 : (position <= count)) (PreH8 : (3 <= count)) (PreH9 : (count <= 50000)) (PreH10 : (0 <= best)) (PreH11 : (best <= position)) (PreH12 : (((@Zlength Z) (path)) = position)) (PreH13 : (CyclePrefix rows count path previous current )) (PreH14 : (ReseatingTallies count path visited forward backward best )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  EX (seen_after: (@list Z))  (forward_after: (@list Z))  (backward_after: (@list Z)) ,
  “ (MinReseatingCost rows count (-1) ) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count seen_after )
  **  (IntArray.full clockwise count forward_after )
  **  (IntArray.full counterclockwise count backward_after )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH2 : ((Znth current visited 0) = 0)) (PreH3 : (current < count)) (PreH4 : (current >= 0)) (PreH5 : (position < count)) (PreH6 : (0 <= position)) (PreH7 : (position <= count)) (PreH8 : (3 <= count)) (PreH9 : (count <= 50000)) (PreH10 : (0 <= best)) (PreH11 : (best <= position)) (PreH12 : (((@Zlength Z) (path)) = position)) (PreH13 : (CyclePrefix rows count path previous current )) (PreH14 : (ReseatingTallies count path visited forward backward best )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  “ (MinReseatingCost rows count (-1) ) ”
  &&  emp
).

Definition min_reseating_cost_return_wit_5_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH2 : ((Znth current visited 0) = 0)) (PreH3 : (current < count)) (PreH4 : (current >= 0)) (PreH5 : (position < count)) (PreH6 : (0 <= position)) (PreH7 : (position <= count)) (PreH8 : (3 <= count)) (PreH9 : (count <= 50000)) (PreH10 : (0 <= best)) (PreH11 : (best <= position)) (PreH12 : (((@Zlength Z) (path)) = position)) (PreH13 : (CyclePrefix rows count path previous current )) (PreH14 : (ReseatingTallies count path visited forward backward best )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (MinReseatingCost rows count (-1) )
.

Definition min_reseating_cost_return_wit_6 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current >= count)) (PreH2 : (current >= 0)) (PreH3 : (position < count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  EX (seen_after: (@list Z))  (forward_after: (@list Z))  (backward_after: (@list Z)) ,
  “ (MinReseatingCost rows count (-1) ) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count seen_after )
  **  (IntArray.full clockwise count forward_after )
  **  (IntArray.full counterclockwise count backward_after )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current >= count)) (PreH2 : (current >= 0)) (PreH3 : (position < count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  “ (MinReseatingCost rows count (-1) ) ”
  &&  emp
).

Definition min_reseating_cost_return_wit_6_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current >= count)) (PreH2 : (current >= 0)) (PreH3 : (position < count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (MinReseatingCost rows count (-1) )
.

Definition min_reseating_cost_return_wit_7 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current < 0)) (PreH2 : (position < count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  EX (seen_after: (@list Z))  (forward_after: (@list Z))  (backward_after: (@list Z)) ,
  “ (MinReseatingCost rows count (-1) ) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count seen_after )
  **  (IntArray.full clockwise count forward_after )
  **  (IntArray.full counterclockwise count backward_after )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current < 0)) (PreH2 : (position < count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  “ (MinReseatingCost rows count (-1) ) ”
  &&  emp
).

Definition min_reseating_cost_return_wit_7_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current < 0)) (PreH2 : (position < count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (MinReseatingCost rows count (-1) )
.

Definition min_reseating_cost_return_wit_8 :=
(
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : ((Znth current visited 0) <> 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full seen count visited )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  EX (seen_after: (@list Z))  (forward_after: (@list Z))  (backward_after: (@list Z)) ,
  “ (MinReseatingCost rows count (-1) ) ”
  &&  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count seen_after )
  **  (IntArray.full clockwise count forward_after )
  **  (IntArray.full counterclockwise count backward_after )
) \/
(
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : ((Znth current visited 0) <> 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  TT && emp 
|--
  “ (MinReseatingCost rows count (-1) ) ”
  &&  emp
).

Definition min_reseating_cost_return_wit_8_split_goal_1 :=
forall (rows: (@list (@list Z))) (count: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : ((Znth current visited 0) <> 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (MinReseatingCost rows count (-1) )
.

Definition min_reseating_cost_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg seen i count )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg clockwise i count )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
|--
  “ (i < count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  (((seen + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg clockwise i count )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
.

Definition min_reseating_cost_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg clockwise i count )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
|--
  “ (i < count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  (((clockwise + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg clockwise (i + 1 ) count )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
.

Definition min_reseating_cost_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  (PreH1 : (i < count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray.seg clockwise 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg clockwise (i + 1 ) count )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
|--
  “ (i < count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  (((counterclockwise + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg counterclockwise (i + 1 ) count )
  **  (IntArray.seg clockwise 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg clockwise (i + 1 ) count )
  **  (IntArray.seg seen 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg seen (i + 1 ) count )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
.

Definition min_reseating_cost_partial_solve_wit_4 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= count)) (PreH2 : (0 <= i)) (PreH3 : (i <= count)) (PreH4 : (3 <= count)) (PreH5 : (count <= 50000)),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg seen i count )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg clockwise i count )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg counterclockwise i count )
|--
  “ (i >= count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  ((((neighbors + (0 * (2 * sizeof(INT)))) + (1 * sizeof(INT)))) # Int  |-> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))
  **  (IntArray.missing_i (neighbors + (0 * (2 * sizeof(INT)))) 1 0 2 (Znth 0 rows inhabitant) )
  **  (IntArray2.missing_i neighbors 0 0 count 2 rows )
  **  (IntArray.seg seen 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg clockwise 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg counterclockwise 0 i ((@repeat_Z Z) (0) (i)) )
.

Definition min_reseating_cost_partial_solve_wit_5 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : (current < count)) (PreH2 : (current >= 0)) (PreH3 : (position < count)) (PreH4 : (0 <= position)) (PreH5 : (position <= count)) (PreH6 : (3 <= count)) (PreH7 : (count <= 50000)) (PreH8 : (0 <= best)) (PreH9 : (best <= position)) (PreH10 : (((@Zlength Z) (path)) = position)) (PreH11 : (CyclePrefix rows count path previous current )) (PreH12 : (ReseatingTallies count path visited forward backward best )) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((seen + (current * sizeof(INT)))) # Int  |-> (Znth current visited 0))
  **  (IntArray.missing_i seen current 0 count visited )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_6 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  (PreH1 : ((Znth current visited 0) = 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full seen count visited )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((seen + (current * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i seen current 0 count visited )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_7 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth current visited 0) = 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  ((((neighbors + (current * (2 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.missing_i (neighbors + (current * (2 * sizeof(INT)))) 0 0 2 (Znth current rows inhabitant) )
  **  (IntArray2.missing_i neighbors current 0 count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_8 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth current visited 0) = 0)) (PreH2 : (current < count)) (PreH3 : (current >= 0)) (PreH4 : (position < count)) (PreH5 : (0 <= position)) (PreH6 : (position <= count)) (PreH7 : (3 <= count)) (PreH8 : (count <= 50000)) (PreH9 : (0 <= best)) (PreH10 : (best <= position)) (PreH11 : (((@Zlength Z) (path)) = position)) (PreH12 : (CyclePrefix rows count path previous current )) (PreH13 : (ReseatingTallies count path visited forward backward best )) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  ((((neighbors + (current * (2 * sizeof(INT)))) + (1 * sizeof(INT)))) # Int  |-> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))
  **  (IntArray.missing_i (neighbors + (current * (2 * sizeof(INT)))) 1 0 2 (Znth current rows inhabitant) )
  **  (IntArray2.missing_i neighbors current 0 count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_9 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + (((current - position ) + count ) * sizeof(INT)))) # Int  |-> (Znth ((current - position ) + count ) forward 0))
  **  (IntArray.missing_i clockwise ((current - position ) + count ) 0 count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_10 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + (((current - position ) + count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i clockwise ((current - position ) + count ) 0 count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_11 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + (((current - position ) + count ) * sizeof(INT)))) # Int  |-> (Znth ((current - position ) + count ) forward 0))
  **  (IntArray.missing_i clockwise ((current - position ) + count ) 0 count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_12 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + (((current - position ) + count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i clockwise ((current - position ) + count ) 0 count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_13 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + ((current - position ) * sizeof(INT)))) # Int  |-> (Znth (current - position ) forward 0))
  **  (IntArray.missing_i clockwise (current - position ) 0 count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_14 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + ((current - position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i clockwise (current - position ) 0 count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_15 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + ((current - position ) * sizeof(INT)))) # Int  |-> (Znth (current - position ) forward 0))
  **  (IntArray.missing_i clockwise (current - position ) 0 count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_16 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + ((current - position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i clockwise (current - position ) 0 count forward )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_17 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + (((current - position ) + count ) * sizeof(INT)))) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  (IntArray.missing_i clockwise ((current - position ) + count ) 0 count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_18 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) < 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + (((current - position ) + count ) * sizeof(INT)))) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  (IntArray.missing_i clockwise ((current - position ) + count ) 0 count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_19 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH4 : ((Znth current visited 0) = 0)) (PreH5 : (current < count)) (PreH6 : (current >= 0)) (PreH7 : (position < count)) (PreH8 : (0 <= position)) (PreH9 : (position <= count)) (PreH10 : (3 <= count)) (PreH11 : (count <= 50000)) (PreH12 : (0 <= best)) (PreH13 : (best <= position)) (PreH14 : (((@Zlength Z) (path)) = position)) (PreH15 : (CyclePrefix rows count path previous current )) (PreH16 : (ReseatingTallies count path visited forward backward best )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + ((current - position ) * sizeof(INT)))) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  (IntArray.missing_i clockwise (current - position ) 0 count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_20 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current - position ) >= 0)) (PreH2 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + ((current - position ) * sizeof(INT)))) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  (IntArray.missing_i clockwise (current - position ) 0 count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_21 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH2 : ((current - position ) < 0)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + (((current - position ) + count ) * sizeof(INT)))) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  (IntArray.missing_i clockwise ((current - position ) + count ) 0 count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_22 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH2 : ((current - position ) < 0)) (PreH3 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + (((current - position ) + count ) * sizeof(INT)))) # Int  |-> (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))
  **  (IntArray.missing_i clockwise ((current - position ) + count ) 0 count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_23 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH2 : ((current - position ) >= 0)) (PreH3 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH5 : ((Znth current visited 0) = 0)) (PreH6 : (current < count)) (PreH7 : (current >= 0)) (PreH8 : (position < count)) (PreH9 : (0 <= position)) (PreH10 : (position <= count)) (PreH11 : (3 <= count)) (PreH12 : (count <= 50000)) (PreH13 : (0 <= best)) (PreH14 : (best <= position)) (PreH15 : (((@Zlength Z) (path)) = position)) (PreH16 : (CyclePrefix rows count path previous current )) (PreH17 : (ReseatingTallies count path visited forward backward best )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + ((current - position ) * sizeof(INT)))) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  (IntArray.missing_i clockwise (current - position ) 0 count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_24 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH2 : ((current - position ) >= 0)) (PreH3 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((clockwise + ((current - position ) * sizeof(INT)))) # Int  |-> (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))
  **  (IntArray.missing_i clockwise (current - position ) 0 count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
.

Definition min_reseating_cost_partial_solve_wit_25 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) backward 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_26 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_27 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) backward 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_28 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_29 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) backward 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_30 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_31 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) backward 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_32 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_33 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) backward 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_34 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_35 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) backward 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_36 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_37 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) backward 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_38 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_39 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) backward 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_40 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_41 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) backward 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_42 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_43 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) backward 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_44 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_45 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) backward 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_46 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_47 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) backward 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_48 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_49 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) backward 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_50 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_51 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) backward 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_52 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_53 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) backward 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_54 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_55 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
  **  (IntArray.full counterclockwise count backward )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) backward 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_56 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count backward )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_57 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_58 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_59 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_60 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_61 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_62 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_63 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_64 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) >= count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_65 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_66 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_67 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_68 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_69 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_70 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) < 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_71 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH6 : ((Znth current visited 0) = 0)) (PreH7 : (current < count)) (PreH8 : (current >= 0)) (PreH9 : (position < count)) (PreH10 : (0 <= position)) (PreH11 : (position <= count)) (PreH12 : (3 <= count)) (PreH13 : (count <= 50000)) (PreH14 : (0 <= best)) (PreH15 : (best <= position)) (PreH16 : (((@Zlength Z) (path)) = position)) (PreH17 : (CyclePrefix rows count path previous current )) (PreH18 : (ReseatingTallies count path visited forward backward best )) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_72 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((current + position ) < count)) (PreH2 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH3 : ((current - position ) >= 0)) (PreH4 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_73 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_74 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_75 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_76 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_77 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best) ”
  &&  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_78 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best) ”
  &&  “ ((current + position ) >= count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_79 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best) ”
  &&  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_80 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) >= count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0) > best) ”
  &&  “ ((current + position ) >= count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + (((current + position ) - count ) * sizeof(INT)))) # Int  |-> (Znth ((current + position ) - count ) ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise ((current + position ) - count ) 0 count ((@replace_Znth Z) (((current + position ) - count )) (((Znth ((current + position ) - count ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_81 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_82 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_83 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_84 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0))) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > (Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0)) ”
  &&  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) > best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_85 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best) ”
  &&  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_86 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) < 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best) ”
  &&  “ ((current + position ) < count) ”
  &&  “ ((Znth ((current - position ) + count ) ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) < 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) (((current - position ) + count )) (((Znth ((current - position ) + count ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_87 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH7 : ((Znth current visited 0) = 0)) (PreH8 : (current < count)) (PreH9 : (current >= 0)) (PreH10 : (position < count)) (PreH11 : (0 <= position)) (PreH12 : (position <= count)) (PreH13 : (3 <= count)) (PreH14 : (count <= 50000)) (PreH15 : (0 <= best)) (PreH16 : (best <= position)) (PreH17 : (((@Zlength Z) (path)) = position)) (PreH18 : (CyclePrefix rows count path previous current )) (PreH19 : (ReseatingTallies count path visited forward backward best )) (PreH20 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best) ”
  &&  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_88 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best)) (PreH2 : ((current + position ) < count)) (PreH3 : ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best)) (PreH4 : ((current - position ) >= 0)) (PreH5 : (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous)) (PreH6 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous)) (PreH7 : (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0)))) (PreH8 : ((Znth current visited 0) = 0)) (PreH9 : (current < count)) (PreH10 : (current >= 0)) (PreH11 : (position < count)) (PreH12 : (0 <= position)) (PreH13 : (position <= count)) (PreH14 : (3 <= count)) (PreH15 : (count <= 50000)) (PreH16 : (0 <= best)) (PreH17 : (best <= position)) (PreH18 : (((@Zlength Z) (path)) = position)) (PreH19 : (CyclePrefix rows count path previous current )) (PreH20 : (ReseatingTallies count path visited forward backward best )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray.full counterclockwise count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
|--
  “ ((Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0) > best) ”
  &&  “ ((current + position ) < count) ”
  &&  “ ((Znth (current - position ) ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) 0) <= best) ”
  &&  “ ((current - position ) >= 0) ”
  &&  “ (((@Znth Z) (1) ((Znth current rows inhabitant)) (0)) = previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> previous) ”
  &&  “ (((@Znth Z) (0) ((Znth current rows inhabitant)) (0)) <> ((@Znth Z) (1) ((Znth current rows inhabitant)) (0))) ”
  &&  “ ((Znth current visited 0) = 0) ”
  &&  “ (current < count) ”
  &&  “ (current >= 0) ”
  &&  “ (position < count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  (((counterclockwise + ((current + position ) * sizeof(INT)))) # Int  |-> (Znth (current + position ) ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) 0))
  **  (IntArray.missing_i counterclockwise (current + position ) 0 count ((@replace_Znth Z) ((current + position )) (((Znth (current + position ) backward 0) + 1 )) (backward)) )
  **  (IntArray.full clockwise count ((@replace_Znth Z) ((current - position )) (((Znth (current - position ) forward 0) + 1 )) (forward)) )
  **  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count ((@replace_Znth Z) (current) (1) (visited)) )
.

Definition min_reseating_cost_partial_solve_wit_89 :=
forall (rows: (@list (@list Z))) (count: Z) (neighbors: Z) (seen: Z) (clockwise: Z) (counterclockwise: Z) (path: (@list Z)) (visited: (@list Z)) (forward: (@list Z)) (backward: (@list Z)) (position: Z) (best: Z) (current: Z) (previous: Z)  `(Inhabited (@list Z)) (PreH1 : (current = 0)) (PreH2 : (position >= count)) (PreH3 : (0 <= position)) (PreH4 : (position <= count)) (PreH5 : (3 <= count)) (PreH6 : (count <= 50000)) (PreH7 : (0 <= best)) (PreH8 : (best <= position)) (PreH9 : (((@Zlength Z) (path)) = position)) (PreH10 : (CyclePrefix rows count path previous current )) (PreH11 : (ReseatingTallies count path visited forward backward best )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position)))),
  (IntArray2.full neighbors count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
|--
  “ (current = 0) ”
  &&  “ (position >= count) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= count) ”
  &&  “ (3 <= count) ”
  &&  “ (count <= 50000) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= position) ”
  &&  “ (((@Zlength Z) (path)) = position) ”
  &&  “ (CyclePrefix rows count path previous current ) ”
  &&  “ (ReseatingTallies count path visited forward backward best ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < count)) -> ((((0 <= (Znth j forward 0)) /\ ((Znth j forward 0) <= position)) /\ (0 <= (Znth j backward 0))) /\ ((Znth j backward 0) <= position))) ”
  &&  ((((neighbors + (0 * (2 * sizeof(INT)))) + (1 * sizeof(INT)))) # Int  |-> ((@Znth Z) (1) ((Znth 0 rows inhabitant)) (0)))
  **  (IntArray.missing_i (neighbors + (0 * (2 * sizeof(INT)))) 1 0 2 (Znth 0 rows inhabitant) )
  **  (IntArray2.missing_i neighbors 0 0 count 2 rows )
  **  (IntArray.full seen count visited )
  **  (IntArray.full clockwise count forward )
  **  (IntArray.full counterclockwise count backward )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_min_reseating_cost_safety_wit_1 : min_reseating_cost_safety_wit_1.
Axiom proof_of_min_reseating_cost_safety_wit_2 : min_reseating_cost_safety_wit_2.
Axiom proof_of_min_reseating_cost_safety_wit_3 : min_reseating_cost_safety_wit_3.
Axiom proof_of_min_reseating_cost_safety_wit_4 : min_reseating_cost_safety_wit_4.
Axiom proof_of_min_reseating_cost_safety_wit_5 : min_reseating_cost_safety_wit_5.
Axiom proof_of_min_reseating_cost_safety_wit_6 : min_reseating_cost_safety_wit_6.
Axiom proof_of_min_reseating_cost_safety_wit_7 : min_reseating_cost_safety_wit_7.
Axiom proof_of_min_reseating_cost_safety_wit_8 : min_reseating_cost_safety_wit_8.
Axiom proof_of_min_reseating_cost_safety_wit_9 : min_reseating_cost_safety_wit_9.
Axiom proof_of_min_reseating_cost_safety_wit_10 : min_reseating_cost_safety_wit_10.
Axiom proof_of_min_reseating_cost_safety_wit_11 : min_reseating_cost_safety_wit_11.
Axiom proof_of_min_reseating_cost_safety_wit_12 : min_reseating_cost_safety_wit_12.
Axiom proof_of_min_reseating_cost_safety_wit_13 : min_reseating_cost_safety_wit_13.
Axiom proof_of_min_reseating_cost_safety_wit_14 : min_reseating_cost_safety_wit_14.
Axiom proof_of_min_reseating_cost_safety_wit_15 : min_reseating_cost_safety_wit_15.
Axiom proof_of_min_reseating_cost_safety_wit_16 : min_reseating_cost_safety_wit_16.
Axiom proof_of_min_reseating_cost_safety_wit_17 : min_reseating_cost_safety_wit_17.
Axiom proof_of_min_reseating_cost_safety_wit_18 : min_reseating_cost_safety_wit_18.
Axiom proof_of_min_reseating_cost_safety_wit_19 : min_reseating_cost_safety_wit_19.
Axiom proof_of_min_reseating_cost_safety_wit_20 : min_reseating_cost_safety_wit_20.
Axiom proof_of_min_reseating_cost_safety_wit_21 : min_reseating_cost_safety_wit_21.
Axiom proof_of_min_reseating_cost_safety_wit_22 : min_reseating_cost_safety_wit_22.
Axiom proof_of_min_reseating_cost_safety_wit_23 : min_reseating_cost_safety_wit_23.
Axiom proof_of_min_reseating_cost_safety_wit_24 : min_reseating_cost_safety_wit_24.
Axiom proof_of_min_reseating_cost_safety_wit_25 : min_reseating_cost_safety_wit_25.
Axiom proof_of_min_reseating_cost_safety_wit_26 : min_reseating_cost_safety_wit_26.
Axiom proof_of_min_reseating_cost_safety_wit_27 : min_reseating_cost_safety_wit_27.
Axiom proof_of_min_reseating_cost_safety_wit_28 : min_reseating_cost_safety_wit_28.
Axiom proof_of_min_reseating_cost_safety_wit_29 : min_reseating_cost_safety_wit_29.
Axiom proof_of_min_reseating_cost_safety_wit_30 : min_reseating_cost_safety_wit_30.
Axiom proof_of_min_reseating_cost_safety_wit_31 : min_reseating_cost_safety_wit_31.
Axiom proof_of_min_reseating_cost_safety_wit_32 : min_reseating_cost_safety_wit_32.
Axiom proof_of_min_reseating_cost_safety_wit_33 : min_reseating_cost_safety_wit_33.
Axiom proof_of_min_reseating_cost_safety_wit_34 : min_reseating_cost_safety_wit_34.
Axiom proof_of_min_reseating_cost_safety_wit_35 : min_reseating_cost_safety_wit_35.
Axiom proof_of_min_reseating_cost_safety_wit_36 : min_reseating_cost_safety_wit_36.
Axiom proof_of_min_reseating_cost_safety_wit_37 : min_reseating_cost_safety_wit_37.
Axiom proof_of_min_reseating_cost_safety_wit_38 : min_reseating_cost_safety_wit_38.
Axiom proof_of_min_reseating_cost_safety_wit_39 : min_reseating_cost_safety_wit_39.
Axiom proof_of_min_reseating_cost_safety_wit_40 : min_reseating_cost_safety_wit_40.
Axiom proof_of_min_reseating_cost_safety_wit_41 : min_reseating_cost_safety_wit_41.
Axiom proof_of_min_reseating_cost_safety_wit_42 : min_reseating_cost_safety_wit_42.
Axiom proof_of_min_reseating_cost_safety_wit_43 : min_reseating_cost_safety_wit_43.
Axiom proof_of_min_reseating_cost_safety_wit_44 : min_reseating_cost_safety_wit_44.
Axiom proof_of_min_reseating_cost_safety_wit_45 : min_reseating_cost_safety_wit_45.
Axiom proof_of_min_reseating_cost_safety_wit_46 : min_reseating_cost_safety_wit_46.
Axiom proof_of_min_reseating_cost_safety_wit_47 : min_reseating_cost_safety_wit_47.
Axiom proof_of_min_reseating_cost_safety_wit_48 : min_reseating_cost_safety_wit_48.
Axiom proof_of_min_reseating_cost_safety_wit_49 : min_reseating_cost_safety_wit_49.
Axiom proof_of_min_reseating_cost_safety_wit_50 : min_reseating_cost_safety_wit_50.
Axiom proof_of_min_reseating_cost_safety_wit_51 : min_reseating_cost_safety_wit_51.
Axiom proof_of_min_reseating_cost_safety_wit_52 : min_reseating_cost_safety_wit_52.
Axiom proof_of_min_reseating_cost_safety_wit_53 : min_reseating_cost_safety_wit_53.
Axiom proof_of_min_reseating_cost_safety_wit_54 : min_reseating_cost_safety_wit_54.
Axiom proof_of_min_reseating_cost_safety_wit_55 : min_reseating_cost_safety_wit_55.
Axiom proof_of_min_reseating_cost_safety_wit_56 : min_reseating_cost_safety_wit_56.
Axiom proof_of_min_reseating_cost_safety_wit_57 : min_reseating_cost_safety_wit_57.
Axiom proof_of_min_reseating_cost_safety_wit_58 : min_reseating_cost_safety_wit_58.
Axiom proof_of_min_reseating_cost_safety_wit_59 : min_reseating_cost_safety_wit_59.
Axiom proof_of_min_reseating_cost_safety_wit_60 : min_reseating_cost_safety_wit_60.
Axiom proof_of_min_reseating_cost_safety_wit_61 : min_reseating_cost_safety_wit_61.
Axiom proof_of_min_reseating_cost_safety_wit_62 : min_reseating_cost_safety_wit_62.
Axiom proof_of_min_reseating_cost_safety_wit_63 : min_reseating_cost_safety_wit_63.
Axiom proof_of_min_reseating_cost_safety_wit_64 : min_reseating_cost_safety_wit_64.
Axiom proof_of_min_reseating_cost_safety_wit_65 : min_reseating_cost_safety_wit_65.
Axiom proof_of_min_reseating_cost_safety_wit_66 : min_reseating_cost_safety_wit_66.
Axiom proof_of_min_reseating_cost_safety_wit_67 : min_reseating_cost_safety_wit_67.
Axiom proof_of_min_reseating_cost_safety_wit_68 : min_reseating_cost_safety_wit_68.
Axiom proof_of_min_reseating_cost_safety_wit_69 : min_reseating_cost_safety_wit_69.
Axiom proof_of_min_reseating_cost_safety_wit_70 : min_reseating_cost_safety_wit_70.
Axiom proof_of_min_reseating_cost_safety_wit_71 : min_reseating_cost_safety_wit_71.
Axiom proof_of_min_reseating_cost_safety_wit_72 : min_reseating_cost_safety_wit_72.
Axiom proof_of_min_reseating_cost_safety_wit_73 : min_reseating_cost_safety_wit_73.
Axiom proof_of_min_reseating_cost_safety_wit_74 : min_reseating_cost_safety_wit_74.
Axiom proof_of_min_reseating_cost_safety_wit_75 : min_reseating_cost_safety_wit_75.
Axiom proof_of_min_reseating_cost_safety_wit_76 : min_reseating_cost_safety_wit_76.
Axiom proof_of_min_reseating_cost_safety_wit_77 : min_reseating_cost_safety_wit_77.
Axiom proof_of_min_reseating_cost_safety_wit_78 : min_reseating_cost_safety_wit_78.
Axiom proof_of_min_reseating_cost_safety_wit_79 : min_reseating_cost_safety_wit_79.
Axiom proof_of_min_reseating_cost_safety_wit_80 : min_reseating_cost_safety_wit_80.
Axiom proof_of_min_reseating_cost_safety_wit_81 : min_reseating_cost_safety_wit_81.
Axiom proof_of_min_reseating_cost_safety_wit_82 : min_reseating_cost_safety_wit_82.
Axiom proof_of_min_reseating_cost_safety_wit_83 : min_reseating_cost_safety_wit_83.
Axiom proof_of_min_reseating_cost_safety_wit_84 : min_reseating_cost_safety_wit_84.
Axiom proof_of_min_reseating_cost_safety_wit_85 : min_reseating_cost_safety_wit_85.
Axiom proof_of_min_reseating_cost_safety_wit_86 : min_reseating_cost_safety_wit_86.
Axiom proof_of_min_reseating_cost_safety_wit_87 : min_reseating_cost_safety_wit_87.
Axiom proof_of_min_reseating_cost_safety_wit_88 : min_reseating_cost_safety_wit_88.
Axiom proof_of_min_reseating_cost_safety_wit_89 : min_reseating_cost_safety_wit_89.
Axiom proof_of_min_reseating_cost_safety_wit_90 : min_reseating_cost_safety_wit_90.
Axiom proof_of_min_reseating_cost_safety_wit_91 : min_reseating_cost_safety_wit_91.
Axiom proof_of_min_reseating_cost_safety_wit_92 : min_reseating_cost_safety_wit_92.
Axiom proof_of_min_reseating_cost_safety_wit_93 : min_reseating_cost_safety_wit_93.
Axiom proof_of_min_reseating_cost_safety_wit_94 : min_reseating_cost_safety_wit_94.
Axiom proof_of_min_reseating_cost_safety_wit_95 : min_reseating_cost_safety_wit_95.
Axiom proof_of_min_reseating_cost_safety_wit_96 : min_reseating_cost_safety_wit_96.
Axiom proof_of_min_reseating_cost_safety_wit_97 : min_reseating_cost_safety_wit_97.
Axiom proof_of_min_reseating_cost_safety_wit_98 : min_reseating_cost_safety_wit_98.
Axiom proof_of_min_reseating_cost_safety_wit_99 : min_reseating_cost_safety_wit_99.
Axiom proof_of_min_reseating_cost_safety_wit_100 : min_reseating_cost_safety_wit_100.
Axiom proof_of_min_reseating_cost_safety_wit_101 : min_reseating_cost_safety_wit_101.
Axiom proof_of_min_reseating_cost_safety_wit_102 : min_reseating_cost_safety_wit_102.
Axiom proof_of_min_reseating_cost_safety_wit_103 : min_reseating_cost_safety_wit_103.
Axiom proof_of_min_reseating_cost_safety_wit_104 : min_reseating_cost_safety_wit_104.
Axiom proof_of_min_reseating_cost_safety_wit_105 : min_reseating_cost_safety_wit_105.
Axiom proof_of_min_reseating_cost_safety_wit_106 : min_reseating_cost_safety_wit_106.
Axiom proof_of_min_reseating_cost_safety_wit_107 : min_reseating_cost_safety_wit_107.
Axiom proof_of_min_reseating_cost_safety_wit_108 : min_reseating_cost_safety_wit_108.
Axiom proof_of_min_reseating_cost_safety_wit_109 : min_reseating_cost_safety_wit_109.
Axiom proof_of_min_reseating_cost_safety_wit_110 : min_reseating_cost_safety_wit_110.
Axiom proof_of_min_reseating_cost_safety_wit_111 : min_reseating_cost_safety_wit_111.
Axiom proof_of_min_reseating_cost_safety_wit_112 : min_reseating_cost_safety_wit_112.
Axiom proof_of_min_reseating_cost_safety_wit_113 : min_reseating_cost_safety_wit_113.
Axiom proof_of_min_reseating_cost_safety_wit_114 : min_reseating_cost_safety_wit_114.
Axiom proof_of_min_reseating_cost_safety_wit_115 : min_reseating_cost_safety_wit_115.
Axiom proof_of_min_reseating_cost_safety_wit_116 : min_reseating_cost_safety_wit_116.
Axiom proof_of_min_reseating_cost_safety_wit_117 : min_reseating_cost_safety_wit_117.
Axiom proof_of_min_reseating_cost_safety_wit_118 : min_reseating_cost_safety_wit_118.
Axiom proof_of_min_reseating_cost_safety_wit_119 : min_reseating_cost_safety_wit_119.
Axiom proof_of_min_reseating_cost_safety_wit_120 : min_reseating_cost_safety_wit_120.
Axiom proof_of_min_reseating_cost_safety_wit_121 : min_reseating_cost_safety_wit_121.
Axiom proof_of_min_reseating_cost_safety_wit_122 : min_reseating_cost_safety_wit_122.
Axiom proof_of_min_reseating_cost_safety_wit_123 : min_reseating_cost_safety_wit_123.
Axiom proof_of_min_reseating_cost_safety_wit_124 : min_reseating_cost_safety_wit_124.
Axiom proof_of_min_reseating_cost_safety_wit_125 : min_reseating_cost_safety_wit_125.
Axiom proof_of_min_reseating_cost_safety_wit_126 : min_reseating_cost_safety_wit_126.
Axiom proof_of_min_reseating_cost_safety_wit_127 : min_reseating_cost_safety_wit_127.
Axiom proof_of_min_reseating_cost_safety_wit_128 : min_reseating_cost_safety_wit_128.
Axiom proof_of_min_reseating_cost_safety_wit_129 : min_reseating_cost_safety_wit_129.
Axiom proof_of_min_reseating_cost_safety_wit_130 : min_reseating_cost_safety_wit_130.
Axiom proof_of_min_reseating_cost_safety_wit_131 : min_reseating_cost_safety_wit_131.
Axiom proof_of_min_reseating_cost_safety_wit_132 : min_reseating_cost_safety_wit_132.
Axiom proof_of_min_reseating_cost_safety_wit_133 : min_reseating_cost_safety_wit_133.
Axiom proof_of_min_reseating_cost_safety_wit_134 : min_reseating_cost_safety_wit_134.
Axiom proof_of_min_reseating_cost_safety_wit_135 : min_reseating_cost_safety_wit_135.
Axiom proof_of_min_reseating_cost_safety_wit_136 : min_reseating_cost_safety_wit_136.
Axiom proof_of_min_reseating_cost_safety_wit_137 : min_reseating_cost_safety_wit_137.
Axiom proof_of_min_reseating_cost_safety_wit_138 : min_reseating_cost_safety_wit_138.
Axiom proof_of_min_reseating_cost_safety_wit_139 : min_reseating_cost_safety_wit_139.
Axiom proof_of_min_reseating_cost_safety_wit_140 : min_reseating_cost_safety_wit_140.
Axiom proof_of_min_reseating_cost_safety_wit_141 : min_reseating_cost_safety_wit_141.
Axiom proof_of_min_reseating_cost_safety_wit_142 : min_reseating_cost_safety_wit_142.
Axiom proof_of_min_reseating_cost_safety_wit_143 : min_reseating_cost_safety_wit_143.
Axiom proof_of_min_reseating_cost_safety_wit_144 : min_reseating_cost_safety_wit_144.
Axiom proof_of_min_reseating_cost_safety_wit_145 : min_reseating_cost_safety_wit_145.
Axiom proof_of_min_reseating_cost_safety_wit_146 : min_reseating_cost_safety_wit_146.
Axiom proof_of_min_reseating_cost_safety_wit_147 : min_reseating_cost_safety_wit_147.
Axiom proof_of_min_reseating_cost_safety_wit_148 : min_reseating_cost_safety_wit_148.
Axiom proof_of_min_reseating_cost_safety_wit_149 : min_reseating_cost_safety_wit_149.
Axiom proof_of_min_reseating_cost_safety_wit_150 : min_reseating_cost_safety_wit_150.
Axiom proof_of_min_reseating_cost_safety_wit_151 : min_reseating_cost_safety_wit_151.
Axiom proof_of_min_reseating_cost_safety_wit_152 : min_reseating_cost_safety_wit_152.
Axiom proof_of_min_reseating_cost_safety_wit_153 : min_reseating_cost_safety_wit_153.
Axiom proof_of_min_reseating_cost_safety_wit_154 : min_reseating_cost_safety_wit_154.
Axiom proof_of_min_reseating_cost_safety_wit_155 : min_reseating_cost_safety_wit_155.
Axiom proof_of_min_reseating_cost_safety_wit_156 : min_reseating_cost_safety_wit_156.
Axiom proof_of_min_reseating_cost_safety_wit_157 : min_reseating_cost_safety_wit_157.
Axiom proof_of_min_reseating_cost_safety_wit_158 : min_reseating_cost_safety_wit_158.
Axiom proof_of_min_reseating_cost_safety_wit_159 : min_reseating_cost_safety_wit_159.
Axiom proof_of_min_reseating_cost_safety_wit_160 : min_reseating_cost_safety_wit_160.
Axiom proof_of_min_reseating_cost_entail_wit_1 : min_reseating_cost_entail_wit_1.
Axiom proof_of_min_reseating_cost_entail_wit_2 : min_reseating_cost_entail_wit_2.
Axiom proof_of_min_reseating_cost_entail_wit_3 : min_reseating_cost_entail_wit_3.
Axiom proof_of_min_reseating_cost_entail_wit_4_1 : min_reseating_cost_entail_wit_4_1.
Axiom proof_of_min_reseating_cost_entail_wit_4_2 : min_reseating_cost_entail_wit_4_2.
Axiom proof_of_min_reseating_cost_entail_wit_4_3 : min_reseating_cost_entail_wit_4_3.
Axiom proof_of_min_reseating_cost_entail_wit_4_4 : min_reseating_cost_entail_wit_4_4.
Axiom proof_of_min_reseating_cost_entail_wit_4_5 : min_reseating_cost_entail_wit_4_5.
Axiom proof_of_min_reseating_cost_entail_wit_4_6 : min_reseating_cost_entail_wit_4_6.
Axiom proof_of_min_reseating_cost_entail_wit_4_7 : min_reseating_cost_entail_wit_4_7.
Axiom proof_of_min_reseating_cost_entail_wit_4_8 : min_reseating_cost_entail_wit_4_8.
Axiom proof_of_min_reseating_cost_entail_wit_4_9 : min_reseating_cost_entail_wit_4_9.
Axiom proof_of_min_reseating_cost_entail_wit_4_10 : min_reseating_cost_entail_wit_4_10.
Axiom proof_of_min_reseating_cost_entail_wit_4_11 : min_reseating_cost_entail_wit_4_11.
Axiom proof_of_min_reseating_cost_entail_wit_4_12 : min_reseating_cost_entail_wit_4_12.
Axiom proof_of_min_reseating_cost_entail_wit_4_13 : min_reseating_cost_entail_wit_4_13.
Axiom proof_of_min_reseating_cost_entail_wit_4_14 : min_reseating_cost_entail_wit_4_14.
Axiom proof_of_min_reseating_cost_entail_wit_4_15 : min_reseating_cost_entail_wit_4_15.
Axiom proof_of_min_reseating_cost_entail_wit_4_16 : min_reseating_cost_entail_wit_4_16.
Axiom proof_of_min_reseating_cost_entail_wit_4_17 : min_reseating_cost_entail_wit_4_17.
Axiom proof_of_min_reseating_cost_entail_wit_4_18 : min_reseating_cost_entail_wit_4_18.
Axiom proof_of_min_reseating_cost_entail_wit_4_19 : min_reseating_cost_entail_wit_4_19.
Axiom proof_of_min_reseating_cost_entail_wit_4_20 : min_reseating_cost_entail_wit_4_20.
Axiom proof_of_min_reseating_cost_entail_wit_4_21 : min_reseating_cost_entail_wit_4_21.
Axiom proof_of_min_reseating_cost_entail_wit_4_22 : min_reseating_cost_entail_wit_4_22.
Axiom proof_of_min_reseating_cost_entail_wit_4_23 : min_reseating_cost_entail_wit_4_23.
Axiom proof_of_min_reseating_cost_entail_wit_4_24 : min_reseating_cost_entail_wit_4_24.
Axiom proof_of_min_reseating_cost_entail_wit_4_25 : min_reseating_cost_entail_wit_4_25.
Axiom proof_of_min_reseating_cost_entail_wit_4_26 : min_reseating_cost_entail_wit_4_26.
Axiom proof_of_min_reseating_cost_entail_wit_4_27 : min_reseating_cost_entail_wit_4_27.
Axiom proof_of_min_reseating_cost_entail_wit_4_28 : min_reseating_cost_entail_wit_4_28.
Axiom proof_of_min_reseating_cost_entail_wit_4_29 : min_reseating_cost_entail_wit_4_29.
Axiom proof_of_min_reseating_cost_entail_wit_4_30 : min_reseating_cost_entail_wit_4_30.
Axiom proof_of_min_reseating_cost_entail_wit_4_31 : min_reseating_cost_entail_wit_4_31.
Axiom proof_of_min_reseating_cost_entail_wit_4_32 : min_reseating_cost_entail_wit_4_32.
Axiom proof_of_min_reseating_cost_return_wit_1 : min_reseating_cost_return_wit_1.
Axiom proof_of_min_reseating_cost_return_wit_2 : min_reseating_cost_return_wit_2.
Axiom proof_of_min_reseating_cost_return_wit_3 : min_reseating_cost_return_wit_3.
Axiom proof_of_min_reseating_cost_return_wit_4 : min_reseating_cost_return_wit_4.
Axiom proof_of_min_reseating_cost_return_wit_5 : min_reseating_cost_return_wit_5.
Axiom proof_of_min_reseating_cost_return_wit_6 : min_reseating_cost_return_wit_6.
Axiom proof_of_min_reseating_cost_return_wit_7 : min_reseating_cost_return_wit_7.
Axiom proof_of_min_reseating_cost_return_wit_8 : min_reseating_cost_return_wit_8.
Axiom proof_of_min_reseating_cost_partial_solve_wit_1 : min_reseating_cost_partial_solve_wit_1.
Axiom proof_of_min_reseating_cost_partial_solve_wit_2 : min_reseating_cost_partial_solve_wit_2.
Axiom proof_of_min_reseating_cost_partial_solve_wit_3 : min_reseating_cost_partial_solve_wit_3.
Axiom proof_of_min_reseating_cost_partial_solve_wit_4 : min_reseating_cost_partial_solve_wit_4.
Axiom proof_of_min_reseating_cost_partial_solve_wit_5 : min_reseating_cost_partial_solve_wit_5.
Axiom proof_of_min_reseating_cost_partial_solve_wit_6 : min_reseating_cost_partial_solve_wit_6.
Axiom proof_of_min_reseating_cost_partial_solve_wit_7 : min_reseating_cost_partial_solve_wit_7.
Axiom proof_of_min_reseating_cost_partial_solve_wit_8 : min_reseating_cost_partial_solve_wit_8.
Axiom proof_of_min_reseating_cost_partial_solve_wit_9 : min_reseating_cost_partial_solve_wit_9.
Axiom proof_of_min_reseating_cost_partial_solve_wit_10 : min_reseating_cost_partial_solve_wit_10.
Axiom proof_of_min_reseating_cost_partial_solve_wit_11 : min_reseating_cost_partial_solve_wit_11.
Axiom proof_of_min_reseating_cost_partial_solve_wit_12 : min_reseating_cost_partial_solve_wit_12.
Axiom proof_of_min_reseating_cost_partial_solve_wit_13 : min_reseating_cost_partial_solve_wit_13.
Axiom proof_of_min_reseating_cost_partial_solve_wit_14 : min_reseating_cost_partial_solve_wit_14.
Axiom proof_of_min_reseating_cost_partial_solve_wit_15 : min_reseating_cost_partial_solve_wit_15.
Axiom proof_of_min_reseating_cost_partial_solve_wit_16 : min_reseating_cost_partial_solve_wit_16.
Axiom proof_of_min_reseating_cost_partial_solve_wit_17 : min_reseating_cost_partial_solve_wit_17.
Axiom proof_of_min_reseating_cost_partial_solve_wit_18 : min_reseating_cost_partial_solve_wit_18.
Axiom proof_of_min_reseating_cost_partial_solve_wit_19 : min_reseating_cost_partial_solve_wit_19.
Axiom proof_of_min_reseating_cost_partial_solve_wit_20 : min_reseating_cost_partial_solve_wit_20.
Axiom proof_of_min_reseating_cost_partial_solve_wit_21 : min_reseating_cost_partial_solve_wit_21.
Axiom proof_of_min_reseating_cost_partial_solve_wit_22 : min_reseating_cost_partial_solve_wit_22.
Axiom proof_of_min_reseating_cost_partial_solve_wit_23 : min_reseating_cost_partial_solve_wit_23.
Axiom proof_of_min_reseating_cost_partial_solve_wit_24 : min_reseating_cost_partial_solve_wit_24.
Axiom proof_of_min_reseating_cost_partial_solve_wit_25 : min_reseating_cost_partial_solve_wit_25.
Axiom proof_of_min_reseating_cost_partial_solve_wit_26 : min_reseating_cost_partial_solve_wit_26.
Axiom proof_of_min_reseating_cost_partial_solve_wit_27 : min_reseating_cost_partial_solve_wit_27.
Axiom proof_of_min_reseating_cost_partial_solve_wit_28 : min_reseating_cost_partial_solve_wit_28.
Axiom proof_of_min_reseating_cost_partial_solve_wit_29 : min_reseating_cost_partial_solve_wit_29.
Axiom proof_of_min_reseating_cost_partial_solve_wit_30 : min_reseating_cost_partial_solve_wit_30.
Axiom proof_of_min_reseating_cost_partial_solve_wit_31 : min_reseating_cost_partial_solve_wit_31.
Axiom proof_of_min_reseating_cost_partial_solve_wit_32 : min_reseating_cost_partial_solve_wit_32.
Axiom proof_of_min_reseating_cost_partial_solve_wit_33 : min_reseating_cost_partial_solve_wit_33.
Axiom proof_of_min_reseating_cost_partial_solve_wit_34 : min_reseating_cost_partial_solve_wit_34.
Axiom proof_of_min_reseating_cost_partial_solve_wit_35 : min_reseating_cost_partial_solve_wit_35.
Axiom proof_of_min_reseating_cost_partial_solve_wit_36 : min_reseating_cost_partial_solve_wit_36.
Axiom proof_of_min_reseating_cost_partial_solve_wit_37 : min_reseating_cost_partial_solve_wit_37.
Axiom proof_of_min_reseating_cost_partial_solve_wit_38 : min_reseating_cost_partial_solve_wit_38.
Axiom proof_of_min_reseating_cost_partial_solve_wit_39 : min_reseating_cost_partial_solve_wit_39.
Axiom proof_of_min_reseating_cost_partial_solve_wit_40 : min_reseating_cost_partial_solve_wit_40.
Axiom proof_of_min_reseating_cost_partial_solve_wit_41 : min_reseating_cost_partial_solve_wit_41.
Axiom proof_of_min_reseating_cost_partial_solve_wit_42 : min_reseating_cost_partial_solve_wit_42.
Axiom proof_of_min_reseating_cost_partial_solve_wit_43 : min_reseating_cost_partial_solve_wit_43.
Axiom proof_of_min_reseating_cost_partial_solve_wit_44 : min_reseating_cost_partial_solve_wit_44.
Axiom proof_of_min_reseating_cost_partial_solve_wit_45 : min_reseating_cost_partial_solve_wit_45.
Axiom proof_of_min_reseating_cost_partial_solve_wit_46 : min_reseating_cost_partial_solve_wit_46.
Axiom proof_of_min_reseating_cost_partial_solve_wit_47 : min_reseating_cost_partial_solve_wit_47.
Axiom proof_of_min_reseating_cost_partial_solve_wit_48 : min_reseating_cost_partial_solve_wit_48.
Axiom proof_of_min_reseating_cost_partial_solve_wit_49 : min_reseating_cost_partial_solve_wit_49.
Axiom proof_of_min_reseating_cost_partial_solve_wit_50 : min_reseating_cost_partial_solve_wit_50.
Axiom proof_of_min_reseating_cost_partial_solve_wit_51 : min_reseating_cost_partial_solve_wit_51.
Axiom proof_of_min_reseating_cost_partial_solve_wit_52 : min_reseating_cost_partial_solve_wit_52.
Axiom proof_of_min_reseating_cost_partial_solve_wit_53 : min_reseating_cost_partial_solve_wit_53.
Axiom proof_of_min_reseating_cost_partial_solve_wit_54 : min_reseating_cost_partial_solve_wit_54.
Axiom proof_of_min_reseating_cost_partial_solve_wit_55 : min_reseating_cost_partial_solve_wit_55.
Axiom proof_of_min_reseating_cost_partial_solve_wit_56 : min_reseating_cost_partial_solve_wit_56.
Axiom proof_of_min_reseating_cost_partial_solve_wit_57 : min_reseating_cost_partial_solve_wit_57.
Axiom proof_of_min_reseating_cost_partial_solve_wit_58 : min_reseating_cost_partial_solve_wit_58.
Axiom proof_of_min_reseating_cost_partial_solve_wit_59 : min_reseating_cost_partial_solve_wit_59.
Axiom proof_of_min_reseating_cost_partial_solve_wit_60 : min_reseating_cost_partial_solve_wit_60.
Axiom proof_of_min_reseating_cost_partial_solve_wit_61 : min_reseating_cost_partial_solve_wit_61.
Axiom proof_of_min_reseating_cost_partial_solve_wit_62 : min_reseating_cost_partial_solve_wit_62.
Axiom proof_of_min_reseating_cost_partial_solve_wit_63 : min_reseating_cost_partial_solve_wit_63.
Axiom proof_of_min_reseating_cost_partial_solve_wit_64 : min_reseating_cost_partial_solve_wit_64.
Axiom proof_of_min_reseating_cost_partial_solve_wit_65 : min_reseating_cost_partial_solve_wit_65.
Axiom proof_of_min_reseating_cost_partial_solve_wit_66 : min_reseating_cost_partial_solve_wit_66.
Axiom proof_of_min_reseating_cost_partial_solve_wit_67 : min_reseating_cost_partial_solve_wit_67.
Axiom proof_of_min_reseating_cost_partial_solve_wit_68 : min_reseating_cost_partial_solve_wit_68.
Axiom proof_of_min_reseating_cost_partial_solve_wit_69 : min_reseating_cost_partial_solve_wit_69.
Axiom proof_of_min_reseating_cost_partial_solve_wit_70 : min_reseating_cost_partial_solve_wit_70.
Axiom proof_of_min_reseating_cost_partial_solve_wit_71 : min_reseating_cost_partial_solve_wit_71.
Axiom proof_of_min_reseating_cost_partial_solve_wit_72 : min_reseating_cost_partial_solve_wit_72.
Axiom proof_of_min_reseating_cost_partial_solve_wit_73 : min_reseating_cost_partial_solve_wit_73.
Axiom proof_of_min_reseating_cost_partial_solve_wit_74 : min_reseating_cost_partial_solve_wit_74.
Axiom proof_of_min_reseating_cost_partial_solve_wit_75 : min_reseating_cost_partial_solve_wit_75.
Axiom proof_of_min_reseating_cost_partial_solve_wit_76 : min_reseating_cost_partial_solve_wit_76.
Axiom proof_of_min_reseating_cost_partial_solve_wit_77 : min_reseating_cost_partial_solve_wit_77.
Axiom proof_of_min_reseating_cost_partial_solve_wit_78 : min_reseating_cost_partial_solve_wit_78.
Axiom proof_of_min_reseating_cost_partial_solve_wit_79 : min_reseating_cost_partial_solve_wit_79.
Axiom proof_of_min_reseating_cost_partial_solve_wit_80 : min_reseating_cost_partial_solve_wit_80.
Axiom proof_of_min_reseating_cost_partial_solve_wit_81 : min_reseating_cost_partial_solve_wit_81.
Axiom proof_of_min_reseating_cost_partial_solve_wit_82 : min_reseating_cost_partial_solve_wit_82.
Axiom proof_of_min_reseating_cost_partial_solve_wit_83 : min_reseating_cost_partial_solve_wit_83.
Axiom proof_of_min_reseating_cost_partial_solve_wit_84 : min_reseating_cost_partial_solve_wit_84.
Axiom proof_of_min_reseating_cost_partial_solve_wit_85 : min_reseating_cost_partial_solve_wit_85.
Axiom proof_of_min_reseating_cost_partial_solve_wit_86 : min_reseating_cost_partial_solve_wit_86.
Axiom proof_of_min_reseating_cost_partial_solve_wit_87 : min_reseating_cost_partial_solve_wit_87.
Axiom proof_of_min_reseating_cost_partial_solve_wit_88 : min_reseating_cost_partial_solve_wit_88.
Axiom proof_of_min_reseating_cost_partial_solve_wit_89 : min_reseating_cost_partial_solve_wit_89.

End VC_Correct.
