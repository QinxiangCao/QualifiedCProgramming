From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2016.P1563 Require Import toy_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2016.P1563 Require Import toy_c_program_spec.
Import toy_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P1563.toy_lib.
Local Open Scope sac_scope.

(*----- Function toy_puzzle -----*)

Definition toy_puzzle_safety_wit_1 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH6 : (ToyInstructions n m turns lengths )),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition toy_puzzle_safety_wit_2 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH6 : (ToyInstructions n m turns lengths )),
  ((( &( "instruction" ) )) # Int  |->_)
  **  ((( &( "position" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition toy_puzzle_safety_wit_3 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ ((((position + n ) - (Znth instruction lengths 0) ) <> (INT_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition toy_puzzle_safety_wit_4 :=
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ (((position + n ) - (Znth instruction lengths 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((position + n ) - (Znth instruction lengths 0) )) ”
) \/
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ (((position + n ) - (Znth instruction lengths 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((position + n ) - (Znth instruction lengths 0) )) ”
).

Definition toy_puzzle_safety_wit_4_split_goal_1 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ (((position + n ) - (Znth instruction lengths 0) ) <= INT_MAX) ”
.

Definition toy_puzzle_safety_wit_4_split_goal_2 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ ((INT_MIN) <= ((position + n ) - (Znth instruction lengths 0) )) ”
.

Definition toy_puzzle_safety_wit_5 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ ((position + n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + n )) ”
.

Definition toy_puzzle_safety_wit_6 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ (((position + (Znth instruction lengths 0) ) <> (INT_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition toy_puzzle_safety_wit_7 :=
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ ((position + (Znth instruction lengths 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + (Znth instruction lengths 0) )) ”
) \/
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ ((position + (Znth instruction lengths 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + (Znth instruction lengths 0) )) ”
).

Definition toy_puzzle_safety_wit_7_split_goal_1 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ ((position + (Znth instruction lengths 0) ) <= INT_MAX) ”
.

Definition toy_puzzle_safety_wit_7_split_goal_2 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ ((INT_MIN) <= (position + (Znth instruction lengths 0) )) ”
.

Definition toy_puzzle_safety_wit_8 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> (((position + n ) - (Znth instruction lengths 0) ) % ( n ) ))
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ ((instruction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (instruction + 1 )) ”
.

Definition toy_puzzle_safety_wit_9 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> (((position + n ) - (Znth instruction lengths 0) ) % ( n ) ))
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition toy_puzzle_safety_wit_10 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> ((position + (Znth instruction lengths 0) ) % ( n ) ))
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ ((instruction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (instruction + 1 )) ”
.

Definition toy_puzzle_safety_wit_11 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  ((( &( "steps" ) )) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.full direction m turns )
  **  ((( &( "turn" ) )) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.full orientation n faces )
  **  ((( &( "facing" ) )) # Int  |-> (Znth position faces 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> ((position + (Znth instruction lengths 0) ) % ( n ) ))
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition toy_puzzle_entail_wit_1 :=
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH6 : (ToyInstructions n m turns lengths )),
  ((( &( "instruction" ) )) # Int  |-> 0)
  **  ((( &( "position" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
|--
  EX (position: Z)  (instruction: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= position) ”
  &&  “ (position < n) ”
  &&  “ (0 <= instruction) ”
  &&  “ (instruction <= m) ”
  &&  “ (Spec n faces turns lengths instruction position ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1))) ”
  &&  “ (ToyInstructions n m turns lengths ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  ((( &( "instruction" ) )) # Int  |-> instruction)
  **  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
) \/
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (lengths)) = m)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (faces)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH9 : (ToyInstructions n m turns lengths )),
  TT && emp 
|--
  “ (Spec n faces turns lengths 0 0 ) ”
  &&  emp
).

Definition toy_puzzle_entail_wit_1_split_goal_1 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z)  (PreH1 : (((@Zlength Z) (lengths)) = m)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (faces)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (0 <= m)) (PreH7 : (m <= 100000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH9 : (ToyInstructions n m turns lengths )),
  (Spec n faces turns lengths 0 0 )
.

Definition toy_puzzle_entail_wit_2_1 :=
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  (IntArray.full direction m turns )
  **  (IntArray.full orientation n faces )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> (((position + n ) - (Znth instruction lengths 0) ) % ( n ) ))
  **  ((( &( "instruction" ) )) # Int  |-> (instruction + 1 ))
|--
  EX (position_2: Z)  (instruction_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 < n) ”
  &&  “ (0 <= instruction_2) ”
  &&  “ (instruction_2 <= m) ”
  &&  “ (Spec n faces turns lengths instruction_2 position_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1))) ”
  &&  “ (ToyInstructions n m turns lengths ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "instruction" ) )) # Int  |-> instruction_2)
  **  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
) \/
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (((@Zlength Z) (faces)) = n)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (lengths)) = m)) (PreH4 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH5 : (instruction < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (0 <= instruction)) (PreH13 : (instruction <= m)) (PreH14 : (Spec n faces turns lengths instruction position )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH16 : (ToyInstructions n m turns lengths )),
  TT && emp 
|--
  “ (Spec n faces turns lengths (instruction + 1 ) (((position + n ) - (Znth instruction lengths 0) ) % ( n ) ) ) ”
  &&  “ ((((position + n ) - (Znth instruction lengths 0) ) % ( n ) ) < n) ”
  &&  “ (0 <= (((position + n ) - (Znth instruction lengths 0) ) % ( n ) )) ”
  &&  emp
).

Definition toy_puzzle_entail_wit_2_1_split_goal_1 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (((@Zlength Z) (faces)) = n)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (lengths)) = m)) (PreH4 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH5 : (instruction < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (0 <= instruction)) (PreH13 : (instruction <= m)) (PreH14 : (Spec n faces turns lengths instruction position )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH16 : (ToyInstructions n m turns lengths )),
  (Spec n faces turns lengths (instruction + 1 ) (((position + n ) - (Znth instruction lengths 0) ) % ( n ) ) )
.

Definition toy_puzzle_entail_wit_2_1_split_goal_2 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (((@Zlength Z) (faces)) = n)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (lengths)) = m)) (PreH4 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH5 : (instruction < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (0 <= instruction)) (PreH13 : (instruction <= m)) (PreH14 : (Spec n faces turns lengths instruction position )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH16 : (ToyInstructions n m turns lengths )),
  ((((position + n ) - (Znth instruction lengths 0) ) % ( n ) ) < n)
.

Definition toy_puzzle_entail_wit_2_1_split_goal_3 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (((@Zlength Z) (faces)) = n)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (lengths)) = m)) (PreH4 : ((Znth position faces 0) = (Znth instruction turns 0))) (PreH5 : (instruction < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (0 <= instruction)) (PreH13 : (instruction <= m)) (PreH14 : (Spec n faces turns lengths instruction position )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH16 : (ToyInstructions n m turns lengths )),
  (0 <= (((position + n ) - (Znth instruction lengths 0) ) % ( n ) ))
.

Definition toy_puzzle_entail_wit_2_2 :=
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH2 : (instruction < m)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 100000)) (PreH7 : (0 <= position)) (PreH8 : (position < n)) (PreH9 : (0 <= instruction)) (PreH10 : (instruction <= m)) (PreH11 : (Spec n faces turns lengths instruction position )) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH13 : (ToyInstructions n m turns lengths )),
  (IntArray.full distance m lengths )
  **  (IntArray.full direction m turns )
  **  (IntArray.full orientation n faces )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> ((position + (Znth instruction lengths 0) ) % ( n ) ))
  **  ((( &( "instruction" ) )) # Int  |-> (instruction + 1 ))
|--
  EX (position_2: Z)  (instruction_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 < n) ”
  &&  “ (0 <= instruction_2) ”
  &&  “ (instruction_2 <= m) ”
  &&  “ (Spec n faces turns lengths instruction_2 position_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1))) ”
  &&  “ (ToyInstructions n m turns lengths ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "orientation" ) )) # Ptr  |-> orientation)
  **  ((( &( "direction" ) )) # Ptr  |-> direction)
  **  ((( &( "distance" ) )) # Ptr  |-> distance)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  ((( &( "instruction" ) )) # Int  |-> instruction_2)
  **  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
) \/
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (((@Zlength Z) (faces)) = n)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (lengths)) = m)) (PreH4 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH5 : (instruction < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (0 <= instruction)) (PreH13 : (instruction <= m)) (PreH14 : (Spec n faces turns lengths instruction position )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH16 : (ToyInstructions n m turns lengths )),
  TT && emp 
|--
  “ (Spec n faces turns lengths (instruction + 1 ) ((position + (Znth instruction lengths 0) ) % ( n ) ) ) ”
  &&  “ (((position + (Znth instruction lengths 0) ) % ( n ) ) < n) ”
  &&  “ (0 <= ((position + (Znth instruction lengths 0) ) % ( n ) )) ”
  &&  emp
).

Definition toy_puzzle_entail_wit_2_2_split_goal_1 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (((@Zlength Z) (faces)) = n)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (lengths)) = m)) (PreH4 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH5 : (instruction < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (0 <= instruction)) (PreH13 : (instruction <= m)) (PreH14 : (Spec n faces turns lengths instruction position )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH16 : (ToyInstructions n m turns lengths )),
  (Spec n faces turns lengths (instruction + 1 ) ((position + (Znth instruction lengths 0) ) % ( n ) ) )
.

Definition toy_puzzle_entail_wit_2_2_split_goal_2 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (((@Zlength Z) (faces)) = n)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (lengths)) = m)) (PreH4 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH5 : (instruction < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (0 <= instruction)) (PreH13 : (instruction <= m)) (PreH14 : (Spec n faces turns lengths instruction position )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH16 : (ToyInstructions n m turns lengths )),
  (((position + (Znth instruction lengths 0) ) % ( n ) ) < n)
.

Definition toy_puzzle_entail_wit_2_2_split_goal_3 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (((@Zlength Z) (faces)) = n)) (PreH2 : (((@Zlength Z) (turns)) = m)) (PreH3 : (((@Zlength Z) (lengths)) = m)) (PreH4 : ((Znth position faces 0) <> (Znth instruction turns 0))) (PreH5 : (instruction < m)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (0 <= m)) (PreH9 : (m <= 100000)) (PreH10 : (0 <= position)) (PreH11 : (position < n)) (PreH12 : (0 <= instruction)) (PreH13 : (instruction <= m)) (PreH14 : (Spec n faces turns lengths instruction position )) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH16 : (ToyInstructions n m turns lengths )),
  (0 <= ((position + (Znth instruction lengths 0) ) % ( n ) ))
.

Definition toy_puzzle_return_wit_1 :=
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : (instruction >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (0 <= instruction)) (PreH9 : (instruction <= m)) (PreH10 : (Spec n faces turns lengths instruction position )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH12 : (ToyInstructions n m turns lengths )),
  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
|--
  “ (Spec n faces turns lengths m position ) ”
  &&  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
) \/
(
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (instruction >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (0 <= instruction)) (PreH9 : (instruction <= m)) (PreH10 : (Spec n faces turns lengths instruction position )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH12 : (ToyInstructions n m turns lengths )),
  TT && emp 
|--
  “ (Spec n faces turns lengths m position ) ”
  &&  emp
).

Definition toy_puzzle_return_wit_1_split_goal_1 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (position: Z) (instruction: Z)  (PreH1 : (instruction >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (0 <= instruction)) (PreH9 : (instruction <= m)) (PreH10 : (Spec n faces turns lengths instruction position )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH12 : (ToyInstructions n m turns lengths )),
  (Spec n faces turns lengths m position )
.

Definition toy_puzzle_partial_solve_wit_1 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : (instruction < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (0 <= instruction)) (PreH9 : (instruction <= m)) (PreH10 : (Spec n faces turns lengths instruction position )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH12 : (ToyInstructions n m turns lengths )),
  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
|--
  “ (instruction < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= position) ”
  &&  “ (position < n) ”
  &&  “ (0 <= instruction) ”
  &&  “ (instruction <= m) ”
  &&  “ (Spec n faces turns lengths instruction position ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1))) ”
  &&  “ (ToyInstructions n m turns lengths ) ”
  &&  (((orientation + (position * sizeof(INT)))) # Int  |-> (Znth position faces 0))
  **  (IntArray.missing_i orientation position 0 n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
.

Definition toy_puzzle_partial_solve_wit_2 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : (instruction < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (0 <= instruction)) (PreH9 : (instruction <= m)) (PreH10 : (Spec n faces turns lengths instruction position )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH12 : (ToyInstructions n m turns lengths )),
  (IntArray.full orientation n faces )
  **  (IntArray.full direction m turns )
  **  (IntArray.full distance m lengths )
|--
  “ (instruction < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= position) ”
  &&  “ (position < n) ”
  &&  “ (0 <= instruction) ”
  &&  “ (instruction <= m) ”
  &&  “ (Spec n faces turns lengths instruction position ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1))) ”
  &&  “ (ToyInstructions n m turns lengths ) ”
  &&  (((direction + (instruction * sizeof(INT)))) # Int  |-> (Znth instruction turns 0))
  **  (IntArray.missing_i direction instruction 0 m turns )
  **  (IntArray.full orientation n faces )
  **  (IntArray.full distance m lengths )
.

Definition toy_puzzle_partial_solve_wit_3 :=
forall (faces: (@list Z)) (turns: (@list Z)) (lengths: (@list Z)) (n: Z) (m: Z) (orientation: Z) (direction: Z) (distance: Z) (position: Z) (instruction: Z)  (PreH1 : (instruction < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 100000)) (PreH6 : (0 <= position)) (PreH7 : (position < n)) (PreH8 : (0 <= instruction)) (PreH9 : (instruction <= m)) (PreH10 : (Spec n faces turns lengths instruction position )) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1)))) (PreH12 : (ToyInstructions n m turns lengths )),
  (IntArray.full direction m turns )
  **  (IntArray.full orientation n faces )
  **  (IntArray.full distance m lengths )
|--
  “ (instruction < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 100000) ”
  &&  “ (0 <= position) ”
  &&  “ (position < n) ”
  &&  “ (0 <= instruction) ”
  &&  “ (instruction <= m) ”
  &&  “ (Spec n faces turns lengths instruction position ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= ((@Znth Z) (j) (faces) (0))) /\ (((@Znth Z) (j) (faces) (0)) <= 1))) ”
  &&  “ (ToyInstructions n m turns lengths ) ”
  &&  (((distance + (instruction * sizeof(INT)))) # Int  |-> (Znth instruction lengths 0))
  **  (IntArray.missing_i distance instruction 0 m lengths )
  **  (IntArray.full direction m turns )
  **  (IntArray.full orientation n faces )
.

Module Type VC_Correct.


Axiom proof_of_toy_puzzle_safety_wit_1 : toy_puzzle_safety_wit_1.
Axiom proof_of_toy_puzzle_safety_wit_2 : toy_puzzle_safety_wit_2.
Axiom proof_of_toy_puzzle_safety_wit_3 : toy_puzzle_safety_wit_3.
Axiom proof_of_toy_puzzle_safety_wit_4 : toy_puzzle_safety_wit_4.
Axiom proof_of_toy_puzzle_safety_wit_5 : toy_puzzle_safety_wit_5.
Axiom proof_of_toy_puzzle_safety_wit_6 : toy_puzzle_safety_wit_6.
Axiom proof_of_toy_puzzle_safety_wit_7 : toy_puzzle_safety_wit_7.
Axiom proof_of_toy_puzzle_safety_wit_8 : toy_puzzle_safety_wit_8.
Axiom proof_of_toy_puzzle_safety_wit_9 : toy_puzzle_safety_wit_9.
Axiom proof_of_toy_puzzle_safety_wit_10 : toy_puzzle_safety_wit_10.
Axiom proof_of_toy_puzzle_safety_wit_11 : toy_puzzle_safety_wit_11.
Axiom proof_of_toy_puzzle_entail_wit_1 : toy_puzzle_entail_wit_1.
Axiom proof_of_toy_puzzle_entail_wit_2_1 : toy_puzzle_entail_wit_2_1.
Axiom proof_of_toy_puzzle_entail_wit_2_2 : toy_puzzle_entail_wit_2_2.
Axiom proof_of_toy_puzzle_return_wit_1 : toy_puzzle_return_wit_1.
Axiom proof_of_toy_puzzle_partial_solve_wit_1 : toy_puzzle_partial_solve_wit_1.
Axiom proof_of_toy_puzzle_partial_solve_wit_2 : toy_puzzle_partial_solve_wit_2.
Axiom proof_of_toy_puzzle_partial_solve_wit_3 : toy_puzzle_partial_solve_wit_3.

End VC_Correct.
