From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2239 Require Import spiral_revision_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2239 Require Import spiral_revision_c_program_spec.
Import spiral_revision_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2239.spiral_revision_lib.
Local Open Scope sac_scope.

(*----- Function spiral -----*)

Definition spiral_safety_wit_1 :=
forall (n: Z) (i: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 30000)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)),
  ((( &( "offset" ) )) # Int  |->_)
  **  ((( &( "col" ) )) # Int  |-> j)
  **  ((( &( "row" ) )) # Int  |-> i)
  **  ((( &( "side" ) )) # Int  |-> n)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition spiral_safety_wit_2 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (1 <= n)) (PreH2 : (n <= 30000)) (PreH3 : (1 <= side)) (PreH4 : (side <= n)) (PreH5 : (1 <= row)) (PreH6 : (row <= side)) (PreH7 : (1 <= col)) (PreH8 : (col <= side)) (PreH9 : (0 <= offset)) (PreH10 : (offset <= 900000000)) (PreH11 : ((offset + (side * side ) ) = (n * n ))) (PreH12 : (SpiralMatrix n g )) (PreH13 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_3 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 30000)) (PreH4 : (1 <= side)) (PreH5 : (side <= n)) (PreH6 : (1 <= row)) (PreH7 : (row <= side)) (PreH8 : (1 <= col)) (PreH9 : (col <= side)) (PreH10 : (0 <= offset)) (PreH11 : (offset <= 900000000)) (PreH12 : ((offset + (side * side ) ) = (n * n ))) (PreH13 : (SpiralMatrix n g )) (PreH14 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_4 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((offset + (4 * (side - 1 ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + (4 * (side - 1 ) ) )) ”
.

Definition spiral_safety_wit_5 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((4 * (side - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * (side - 1 ) )) ”
.

Definition spiral_safety_wit_6 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((side - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (side - 1 )) ”
.

Definition spiral_safety_wit_7 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition spiral_safety_wit_8 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_9 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> (offset + (4 * (side - 1 ) ) ))
|--
  “ ((side - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (side - 2 )) ”
.

Definition spiral_safety_wit_10 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> (offset + (4 * (side - 1 ) ) ))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition spiral_safety_wit_11 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> (side - 2 ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> (offset + (4 * (side - 1 ) ) ))
|--
  “ ((row - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row - 1 )) ”
.

Definition spiral_safety_wit_12 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> (side - 2 ))
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> (offset + (4 * (side - 1 ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_13 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> (side - 2 ))
  **  ((( &( "row" ) )) # Int  |-> (row - 1 ))
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> (offset + (4 * (side - 1 ) ) ))
|--
  “ ((col - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (col - 1 )) ”
.

Definition spiral_safety_wit_14 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> (side - 2 ))
  **  ((( &( "row" ) )) # Int  |-> (row - 1 ))
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> (offset + (4 * (side - 1 ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_15 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row >= side)) (PreH2 : (col > 1)) (PreH3 : (row > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 30000)) (PreH6 : (1 <= side)) (PreH7 : (side <= n)) (PreH8 : (1 <= row)) (PreH9 : (row <= side)) (PreH10 : (1 <= col)) (PreH11 : (col <= side)) (PreH12 : (0 <= offset)) (PreH13 : (offset <= 900000000)) (PreH14 : ((offset + (side * side ) ) = (n * n ))) (PreH15 : (SpiralMatrix n g )) (PreH16 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_16 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 30000)) (PreH4 : (1 <= side)) (PreH5 : (side <= n)) (PreH6 : (1 <= row)) (PreH7 : (row <= side)) (PreH8 : (1 <= col)) (PreH9 : (col <= side)) (PreH10 : (0 <= offset)) (PreH11 : (offset <= 900000000)) (PreH12 : ((offset + (side * side ) ) = (n * n ))) (PreH13 : (SpiralMatrix n g )) (PreH14 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_17 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col <= 1)) (PreH2 : (row > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 30000)) (PreH5 : (1 <= side)) (PreH6 : (side <= n)) (PreH7 : (1 <= row)) (PreH8 : (row <= side)) (PreH9 : (1 <= col)) (PreH10 : (col <= side)) (PreH11 : (0 <= offset)) (PreH12 : (offset <= 900000000)) (PreH13 : ((offset + (side * side ) ) = (n * n ))) (PreH14 : (SpiralMatrix n g )) (PreH15 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_18 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col >= side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_19 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = 1)) (PreH2 : (row >= side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ False ”
.

Definition spiral_safety_wit_20 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> 1)) (PreH2 : (row <= 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 30000)) (PreH5 : (1 <= side)) (PreH6 : (side <= n)) (PreH7 : (1 <= row)) (PreH8 : (row <= side)) (PreH9 : (1 <= col)) (PreH10 : (col <= side)) (PreH11 : (0 <= offset)) (PreH12 : (offset <= 900000000)) (PreH13 : ((offset + (side * side ) ) = (n * n ))) (PreH14 : (SpiralMatrix n g )) (PreH15 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ False ”
.

Definition spiral_safety_wit_21 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = 1)) (PreH2 : (col <= 1)) (PreH3 : (row > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 30000)) (PreH6 : (1 <= side)) (PreH7 : (side <= n)) (PreH8 : (1 <= row)) (PreH9 : (row <= side)) (PreH10 : (1 <= col)) (PreH11 : (col <= side)) (PreH12 : (0 <= offset)) (PreH13 : (offset <= 900000000)) (PreH14 : ((offset + (side * side ) ) = (n * n ))) (PreH15 : (SpiralMatrix n g )) (PreH16 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ False ”
.

Definition spiral_safety_wit_22 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = 1)) (PreH2 : (col >= side)) (PreH3 : (row < side)) (PreH4 : (col > 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ False ”
.

Definition spiral_safety_wit_23 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = 1)) (PreH2 : (row <= 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 30000)) (PreH5 : (1 <= side)) (PreH6 : (side <= n)) (PreH7 : (1 <= row)) (PreH8 : (row <= side)) (PreH9 : (1 <= col)) (PreH10 : (col <= side)) (PreH11 : (0 <= offset)) (PreH12 : (offset <= 900000000)) (PreH13 : ((offset + (side * side ) ) = (n * n ))) (PreH14 : (SpiralMatrix n g )) (PreH15 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((offset + col ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + col )) ”
.

Definition spiral_safety_wit_24 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (col <= 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ False ”
.

Definition spiral_safety_wit_25 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col <> side)) (PreH2 : (row <> 1)) (PreH3 : (col >= side)) (PreH4 : (row < side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ False ”
.

Definition spiral_safety_wit_26 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (col >= side)) (PreH4 : (row < side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((((offset + side ) + row ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((offset + side ) + row ) - 1 )) ”
.

Definition spiral_safety_wit_27 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (row >= side)) (PreH4 : (col > 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((((offset + side ) + row ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((offset + side ) + row ) - 1 )) ”
.

Definition spiral_safety_wit_28 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (col >= side)) (PreH4 : (row < side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (((offset + side ) + row ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((offset + side ) + row )) ”
.

Definition spiral_safety_wit_29 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (row >= side)) (PreH4 : (col > 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (((offset + side ) + row ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((offset + side ) + row )) ”
.

Definition spiral_safety_wit_30 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (col >= side)) (PreH4 : (row < side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((offset + side ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + side )) ”
.

Definition spiral_safety_wit_31 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (row >= side)) (PreH4 : (col > 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((offset + side ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + side )) ”
.

Definition spiral_safety_wit_32 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (row >= side)) (PreH4 : (col > 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_33 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (col >= side)) (PreH4 : (row < side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_34 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (row >= side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ False ”
.

Definition spiral_safety_wit_35 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((((offset + (3 * side ) ) - col ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((offset + (3 * side ) ) - col ) - 1 )) ”
.

Definition spiral_safety_wit_36 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (row >= side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((((offset + (3 * side ) ) - col ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((offset + (3 * side ) ) - col ) - 1 )) ”
.

Definition spiral_safety_wit_37 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (((offset + (3 * side ) ) - col ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((offset + (3 * side ) ) - col )) ”
.

Definition spiral_safety_wit_38 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (row >= side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (((offset + (3 * side ) ) - col ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((offset + (3 * side ) ) - col )) ”
.

Definition spiral_safety_wit_39 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((offset + (3 * side ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + (3 * side ) )) ”
.

Definition spiral_safety_wit_40 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (row >= side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((offset + (3 * side ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + (3 * side ) )) ”
.

Definition spiral_safety_wit_41 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((3 * side ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * side )) ”
.

Definition spiral_safety_wit_42 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (row >= side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((3 * side ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * side )) ”
.

Definition spiral_safety_wit_43 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (row >= side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition spiral_safety_wit_44 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition spiral_safety_wit_45 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (row >= side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_46 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition spiral_safety_wit_47 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((((offset + (4 * side ) ) - row ) - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((offset + (4 * side ) ) - row ) - 2 )) ”
.

Definition spiral_safety_wit_48 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (((offset + (4 * side ) ) - row ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((offset + (4 * side ) ) - row )) ”
.

Definition spiral_safety_wit_49 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((offset + (4 * side ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (offset + (4 * side ) )) ”
.

Definition spiral_safety_wit_50 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ ((4 * side ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * side )) ”
.

Definition spiral_safety_wit_51 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition spiral_safety_wit_52 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "side" ) )) # Int  |-> side)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "col" ) )) # Int  |-> col)
  **  ((( &( "offset" ) )) # Int  |-> offset)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition spiral_entail_wit_1 :=
(
forall (n: Z) (i: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 30000)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)),
  TT && emp 
|--
  EX (g: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 30000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 900000000) ”
  &&  “ ((0 + (n * n ) ) = (n * n )) ”
  &&  “ (SpiralMatrix n g ) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (0 + (SpiralRank (n) (i) (j)) ))) ”
  &&  emp
) \/
(
forall (n: Z) (i: Z) (j: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 30000)) (PreH3 : (1 <= i)) (PreH4 : (i <= n)) (PreH5 : (1 <= j)) (PreH6 : (j <= n)),
  TT && emp 
|--
  EX (g: (@list (@list Z))) ,
  “ (n <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 900000000) ”
  &&  “ ((0 + (n * n ) ) = (n * n )) ”
  &&  “ (SpiralMatrix n g ) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (0 + (SpiralRank (n) (i) (j)) ))) ”
  &&  emp
).

Definition spiral_entail_wit_2 :=
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (1 <= n) ”
  &&  “ (n <= 30000) ”
  &&  “ (1 <= (side - 2 )) ”
  &&  “ ((side - 2 ) <= n) ”
  &&  “ (1 <= (row - 1 )) ”
  &&  “ ((row - 1 ) <= (side - 2 )) ”
  &&  “ (1 <= (col - 1 )) ”
  &&  “ ((col - 1 ) <= (side - 2 )) ”
  &&  “ (0 <= (offset + (4 * (side - 1 ) ) )) ”
  &&  “ ((offset + (4 * (side - 1 ) ) ) <= 900000000) ”
  &&  “ (((offset + (4 * (side - 1 ) ) ) + ((side - 2 ) * (side - 2 ) ) ) = (n * n )) ”
  &&  “ (SpiralMatrix n g_2 ) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = ((offset + (4 * (side - 1 ) ) ) + (SpiralRank ((side - 2 )) ((row - 1 )) ((col - 1 ))) ))) ”
  &&  emp
) \/
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = ((offset + (4 * (side - 1 ) ) ) + (SpiralRank ((side - 2 )) ((row - 1 )) ((col - 1 ))) ))) ”
  &&  “ (((offset + (4 * (side - 1 ) ) ) + ((side - 2 ) * (side - 2 ) ) ) = (n * n )) ”
  &&  “ ((offset + (4 * (side - 1 ) ) ) <= 900000000) ”
  &&  emp
).

Definition spiral_entail_wit_2_split_goal_1 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = ((offset + (4 * (side - 1 ) ) ) + (SpiralRank ((side - 2 )) ((row - 1 )) ((col - 1 ))) )))
.

Definition spiral_entail_wit_2_split_goal_2 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  (((offset + (4 * (side - 1 ) ) ) + ((side - 2 ) * (side - 2 ) ) ) = (n * n ))
.

Definition spiral_entail_wit_2_split_goal_3 :=
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col < side)) (PreH2 : (row < side)) (PreH3 : (col > 1)) (PreH4 : (row > 1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 30000)) (PreH7 : (1 <= side)) (PreH8 : (side <= n)) (PreH9 : (1 <= row)) (PreH10 : (row <= side)) (PreH11 : (1 <= col)) (PreH12 : (col <= side)) (PreH13 : (0 <= offset)) (PreH14 : (offset <= 900000000)) (PreH15 : ((offset + (side * side ) ) = (n * n ))) (PreH16 : (SpiralMatrix n g )) (PreH17 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  ((offset + (4 * (side - 1 ) ) ) <= 900000000)
.

Definition spiral_return_wit_1 :=
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + (4 * side ) ) - row ) - 2 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + (4 * side ) ) - row ) - 2 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
) \/
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row <> side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + (4 * side ) ) - row ) - 2 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + (4 * side ) ) - row ) - 2 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
).

Definition spiral_return_wit_2 :=
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (row >= side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + (3 * side ) ) - col ) - 1 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + (3 * side ) ) - col ) - 1 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
) \/
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (row >= side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + (3 * side ) ) - col ) - 1 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + (3 * side ) ) - col ) - 1 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
).

Definition spiral_return_wit_3 :=
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + (3 * side ) ) - col ) - 1 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + (3 * side ) ) - col ) - 1 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
) \/
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = side)) (PreH2 : (col <> side)) (PreH3 : (row <> 1)) (PreH4 : (col <= 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + (3 * side ) ) - col ) - 1 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + (3 * side ) ) - col ) - 1 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
).

Definition spiral_return_wit_4 :=
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (row >= side)) (PreH4 : (col > 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + side ) + row ) - 1 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + side ) + row ) - 1 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
) \/
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (row >= side)) (PreH4 : (col > 1)) (PreH5 : (row > 1)) (PreH6 : (1 <= n)) (PreH7 : (n <= 30000)) (PreH8 : (1 <= side)) (PreH9 : (side <= n)) (PreH10 : (1 <= row)) (PreH11 : (row <= side)) (PreH12 : (1 <= col)) (PreH13 : (col <= side)) (PreH14 : (0 <= offset)) (PreH15 : (offset <= 900000000)) (PreH16 : ((offset + (side * side ) ) = (n * n ))) (PreH17 : (SpiralMatrix n g )) (PreH18 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + side ) + row ) - 1 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + side ) + row ) - 1 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
).

Definition spiral_return_wit_5 :=
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (col >= side)) (PreH4 : (row < side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + side ) + row ) - 1 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + side ) + row ) - 1 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
) \/
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (col = side)) (PreH2 : (row <> 1)) (PreH3 : (col >= side)) (PreH4 : (row < side)) (PreH5 : (col > 1)) (PreH6 : (row > 1)) (PreH7 : (1 <= n)) (PreH8 : (n <= 30000)) (PreH9 : (1 <= side)) (PreH10 : (side <= n)) (PreH11 : (1 <= row)) (PreH12 : (row <= side)) (PreH13 : (1 <= col)) (PreH14 : (col <= side)) (PreH15 : (0 <= offset)) (PreH16 : (offset <= 900000000)) (PreH17 : ((offset + (side * side ) ) = (n * n ))) (PreH18 : (SpiralMatrix n g )) (PreH19 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((((offset + side ) + row ) - 1 ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((((offset + side ) + row ) - 1 ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
).

Definition spiral_return_wit_6 :=
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = 1)) (PreH2 : (row <= 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 30000)) (PreH5 : (1 <= side)) (PreH6 : (side <= n)) (PreH7 : (1 <= row)) (PreH8 : (row <= side)) (PreH9 : (1 <= col)) (PreH10 : (col <= side)) (PreH11 : (0 <= offset)) (PreH12 : (offset <= 900000000)) (PreH13 : ((offset + (side * side ) ) = (n * n ))) (PreH14 : (SpiralMatrix n g )) (PreH15 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((offset + col ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((offset + col ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
) \/
(
forall (n: Z) (i: Z) (j: Z) (side: Z) (row: Z) (col: Z) (offset: Z) (g: (@list (@list Z)))  (PreH1 : (row = 1)) (PreH2 : (row <= 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 30000)) (PreH5 : (1 <= side)) (PreH6 : (side <= n)) (PreH7 : (1 <= row)) (PreH8 : (row <= side)) (PreH9 : (1 <= col)) (PreH10 : (col <= side)) (PreH11 : (0 <= offset)) (PreH12 : (offset <= 900000000)) (PreH13 : ((offset + (side * side ) ) = (n * n ))) (PreH14 : (SpiralMatrix n g )) (PreH15 : forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((SpiralValue (h) (i) (j)) = (offset + (SpiralRank (side) (row) (col)) )))),
  TT && emp 
|--
  EX (g_2: (@list (@list Z))) ,
  “ (SpiralMatrix n g_2 ) ”
  &&  “ ((offset + col ) = (SpiralValue (g_2) (i) (j))) ”
  &&  “ forall (h : (@list (@list Z))), ((SpiralMatrix n h ) -> ((offset + col ) = (SpiralValue (h) (i) (j)))) ”
  &&  emp
).

Module Type VC_Correct.


Axiom proof_of_spiral_safety_wit_1 : spiral_safety_wit_1.
Axiom proof_of_spiral_safety_wit_2 : spiral_safety_wit_2.
Axiom proof_of_spiral_safety_wit_3 : spiral_safety_wit_3.
Axiom proof_of_spiral_safety_wit_4 : spiral_safety_wit_4.
Axiom proof_of_spiral_safety_wit_5 : spiral_safety_wit_5.
Axiom proof_of_spiral_safety_wit_6 : spiral_safety_wit_6.
Axiom proof_of_spiral_safety_wit_7 : spiral_safety_wit_7.
Axiom proof_of_spiral_safety_wit_8 : spiral_safety_wit_8.
Axiom proof_of_spiral_safety_wit_9 : spiral_safety_wit_9.
Axiom proof_of_spiral_safety_wit_10 : spiral_safety_wit_10.
Axiom proof_of_spiral_safety_wit_11 : spiral_safety_wit_11.
Axiom proof_of_spiral_safety_wit_12 : spiral_safety_wit_12.
Axiom proof_of_spiral_safety_wit_13 : spiral_safety_wit_13.
Axiom proof_of_spiral_safety_wit_14 : spiral_safety_wit_14.
Axiom proof_of_spiral_safety_wit_15 : spiral_safety_wit_15.
Axiom proof_of_spiral_safety_wit_16 : spiral_safety_wit_16.
Axiom proof_of_spiral_safety_wit_17 : spiral_safety_wit_17.
Axiom proof_of_spiral_safety_wit_18 : spiral_safety_wit_18.
Axiom proof_of_spiral_safety_wit_19 : spiral_safety_wit_19.
Axiom proof_of_spiral_safety_wit_20 : spiral_safety_wit_20.
Axiom proof_of_spiral_safety_wit_21 : spiral_safety_wit_21.
Axiom proof_of_spiral_safety_wit_22 : spiral_safety_wit_22.
Axiom proof_of_spiral_safety_wit_23 : spiral_safety_wit_23.
Axiom proof_of_spiral_safety_wit_24 : spiral_safety_wit_24.
Axiom proof_of_spiral_safety_wit_25 : spiral_safety_wit_25.
Axiom proof_of_spiral_safety_wit_26 : spiral_safety_wit_26.
Axiom proof_of_spiral_safety_wit_27 : spiral_safety_wit_27.
Axiom proof_of_spiral_safety_wit_28 : spiral_safety_wit_28.
Axiom proof_of_spiral_safety_wit_29 : spiral_safety_wit_29.
Axiom proof_of_spiral_safety_wit_30 : spiral_safety_wit_30.
Axiom proof_of_spiral_safety_wit_31 : spiral_safety_wit_31.
Axiom proof_of_spiral_safety_wit_32 : spiral_safety_wit_32.
Axiom proof_of_spiral_safety_wit_33 : spiral_safety_wit_33.
Axiom proof_of_spiral_safety_wit_34 : spiral_safety_wit_34.
Axiom proof_of_spiral_safety_wit_35 : spiral_safety_wit_35.
Axiom proof_of_spiral_safety_wit_36 : spiral_safety_wit_36.
Axiom proof_of_spiral_safety_wit_37 : spiral_safety_wit_37.
Axiom proof_of_spiral_safety_wit_38 : spiral_safety_wit_38.
Axiom proof_of_spiral_safety_wit_39 : spiral_safety_wit_39.
Axiom proof_of_spiral_safety_wit_40 : spiral_safety_wit_40.
Axiom proof_of_spiral_safety_wit_41 : spiral_safety_wit_41.
Axiom proof_of_spiral_safety_wit_42 : spiral_safety_wit_42.
Axiom proof_of_spiral_safety_wit_43 : spiral_safety_wit_43.
Axiom proof_of_spiral_safety_wit_44 : spiral_safety_wit_44.
Axiom proof_of_spiral_safety_wit_45 : spiral_safety_wit_45.
Axiom proof_of_spiral_safety_wit_46 : spiral_safety_wit_46.
Axiom proof_of_spiral_safety_wit_47 : spiral_safety_wit_47.
Axiom proof_of_spiral_safety_wit_48 : spiral_safety_wit_48.
Axiom proof_of_spiral_safety_wit_49 : spiral_safety_wit_49.
Axiom proof_of_spiral_safety_wit_50 : spiral_safety_wit_50.
Axiom proof_of_spiral_safety_wit_51 : spiral_safety_wit_51.
Axiom proof_of_spiral_safety_wit_52 : spiral_safety_wit_52.
Axiom proof_of_spiral_entail_wit_1 : spiral_entail_wit_1.
Axiom proof_of_spiral_entail_wit_2 : spiral_entail_wit_2.
Axiom proof_of_spiral_return_wit_1 : spiral_return_wit_1.
Axiom proof_of_spiral_return_wit_2 : spiral_return_wit_2.
Axiom proof_of_spiral_return_wit_3 : spiral_return_wit_3.
Axiom proof_of_spiral_return_wit_4 : spiral_return_wit_4.
Axiom proof_of_spiral_return_wit_5 : spiral_return_wit_5.
Axiom proof_of_spiral_return_wit_6 : spiral_return_wit_6.

End VC_Correct.
