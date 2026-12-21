From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1514 Require Import water_city_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1514 Require Import water_city_c_program_spec.
Import water_city_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1514.water_city_lib.
Local Open Scope sac_scope.

(*----- Function city_fill_selection -----*)

Definition city_fill_selection_safety_wit_1 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (value: Z)  (PreH1 : (1 <= cols)) (PreH2 : (cols <= 500)) (PreH3 : (0 <= value)) (PreH4 : (value <= 1)),
  ((( &( "source" ) )) # Int  |->_)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full selected cols old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_fill_selection_safety_wit_2 :=
forall (selected: Z) (cols: Z) (value: Z) (source: Z) (mask: (@list Z))  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= value)) (PreH5 : (value <= 1)) (PreH6 : (0 <= source)) (PreH7 : (source <= cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value))),
  (IntArray.full selected cols ((@replace_Znth Z) (source) (value) (mask)) )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "source" ) )) # Int  |-> source)
|--
  “ ((source + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (source + 1 )) ”
.

Definition city_fill_selection_safety_wit_3 :=
forall (selected: Z) (cols: Z) (value: Z) (source: Z) (mask: (@list Z))  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= value)) (PreH5 : (value <= 1)) (PreH6 : (0 <= source)) (PreH7 : (source <= cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value))),
  (IntArray.full selected cols ((@replace_Znth Z) (source) (value) (mask)) )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "source" ) )) # Int  |-> source)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_fill_selection_entail_wit_1 :=
(
forall (old: (@list Z)) (selected: Z) (cols: Z) (value: Z)  (PreH1 : (1 <= cols)) (PreH2 : (cols <= 500)) (PreH3 : (0 <= value)) (PreH4 : (value <= 1)),
  ((( &( "source" ) )) # Int  |-> 0)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full selected cols old )
|--
  EX (source: Z)  (mask: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 1) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value)) ”
  &&  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  (IntArray.full selected cols mask )
) \/
(
forall (old: (@list Z)) (cols: Z) (value: Z)  (PreH1 : (((@Zlength Z) (old)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= value)) (PreH5 : (value <= 1)),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (old) (0)) = value)) ”
  &&  emp
).

Definition city_fill_selection_entail_wit_1_split_goal_1 :=
forall (old: (@list Z)) (cols: Z) (value: Z)  (PreH1 : (((@Zlength Z) (old)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= value)) (PreH5 : (value <= 1)),
  forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (old) (0)) = value))
.

Definition city_fill_selection_entail_wit_2 :=
(
forall (selected: Z) (cols: Z) (value: Z) (source: Z) (mask: (@list Z))  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= value)) (PreH5 : (value <= 1)) (PreH6 : (0 <= source)) (PreH7 : (source <= cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value))),
  (IntArray.full selected cols ((@replace_Znth Z) (source) (value) (mask)) )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "source" ) )) # Int  |-> (source + 1 ))
|--
  EX (source_2: Z)  (mask_2: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 1) ”
  &&  “ (0 <= source_2) ”
  &&  “ (source_2 <= cols) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < source_2)) -> (((@Znth Z) (i) (mask_2) (0)) = value)) ”
  &&  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  (IntArray.full selected cols mask_2 )
) \/
(
forall (cols: Z) (value: Z) (source: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (source) (value) (mask)))) = cols)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= value)) (PreH6 : (value <= 1)) (PreH7 : (0 <= source)) (PreH8 : (source <= cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < (source + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (source) (value) (mask))) (0)) = value)) ”
  &&  emp
).

Definition city_fill_selection_entail_wit_2_split_goal_1 :=
forall (cols: Z) (value: Z) (source: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (source) (value) (mask)))) = cols)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= value)) (PreH6 : (value <= 1)) (PreH7 : (0 <= source)) (PreH8 : (source <= cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value))),
  forall (i : Z), (((0 <= i) /\ (i < (source + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (source) (value) (mask))) (0)) = value))
.

Definition city_fill_selection_return_wit_1 :=
(
forall (selected: Z) (cols: Z) (value: Z) (source: Z) (mask: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= value)) (PreH5 : (value <= 1)) (PreH6 : (0 <= source)) (PreH7 : (source <= cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value))),
  (IntArray.full selected cols mask )
|--
  EX (mask_2: (@list Z)) ,
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask_2) (0)) = value)) ”
  &&  (IntArray.full selected cols mask_2 )
) \/
(
forall (cols: Z) (value: Z) (source: Z) (mask: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= value)) (PreH5 : (value <= 1)) (PreH6 : (0 <= source)) (PreH7 : (source <= cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = value)) ”
  &&  emp
).

Definition city_fill_selection_return_wit_1_split_goal_1 :=
forall (cols: Z) (value: Z) (source: Z) (mask: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= value)) (PreH5 : (value <= 1)) (PreH6 : (0 <= source)) (PreH7 : (source <= cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value))),
  forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = value))
.

Definition city_fill_selection_partial_solve_wit_1 :=
forall (selected: Z) (cols: Z) (value: Z) (source: Z) (mask: (@list Z))  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= value)) (PreH5 : (value <= 1)) (PreH6 : (0 <= source)) (PreH7 : (source <= cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value))),
  (IntArray.full selected cols mask )
|--
  “ (source < cols) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= value) ”
  &&  “ (value <= 1) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < source)) -> (((@Znth Z) (i) (mask) (0)) = value)) ”
  &&  (((selected + (source * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i selected source 0 cols mask )
.

(*----- Function city_neighbor -----*)

Definition city_neighbor_safety_wit_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < (rows * cols ))) (PreH7 : (0 <= direction)) (PreH8 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |->_)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition city_neighbor_safety_wit_2 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < (rows * cols ))) (PreH7 : (0 <= direction)) (PreH8 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_neighbor_safety_wit_3 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (vertex >= cols)) (PreH2 : (direction = 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((vertex - cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex - cols )) ”
.

Definition city_neighbor_safety_wit_4 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (vertex < cols)) (PreH2 : (direction = 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition city_neighbor_safety_wit_5 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (vertex < cols)) (PreH2 : (direction = 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_neighbor_safety_wit_6 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction <> 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (0 <= direction)) (PreH9 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_neighbor_safety_wit_7 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction = 1)) (PreH2 : (direction <> 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((vertex + cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + cols )) ”
.

Definition city_neighbor_safety_wit_8 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex + cols ) < (rows * cols ))) (PreH2 : (direction = 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((vertex + cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + cols )) ”
.

Definition city_neighbor_safety_wit_9 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex + cols ) >= (rows * cols ))) (PreH2 : (direction = 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition city_neighbor_safety_wit_10 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex + cols ) >= (rows * cols ))) (PreH2 : (direction = 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_neighbor_safety_wit_11 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction <> 1)) (PreH2 : (direction <> 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition city_neighbor_safety_wit_12 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction = 2)) (PreH2 : (direction <> 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((vertex <> (INT_MIN)) \/ (cols <> (-1))) ”
  &&  “ (cols <> 0) ”
.

Definition city_neighbor_safety_wit_13 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction = 2)) (PreH2 : (direction <> 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_neighbor_safety_wit_14 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) > 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((vertex - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex - 1 )) ”
.

Definition city_neighbor_safety_wit_15 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) > 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_neighbor_safety_wit_16 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) <= 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition city_neighbor_safety_wit_17 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) <= 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_neighbor_safety_wit_18 :=
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction <> 2)) (PreH2 : (direction <> 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (((vertex % ( cols ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((vertex % ( cols ) ) + 1 )) ”
) \/
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction <> 2)) (PreH2 : (direction <> 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (((vertex % ( cols ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((vertex % ( cols ) ) + 1 )) ”
).

Definition city_neighbor_safety_wit_18_split_goal_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction <> 2)) (PreH2 : (direction <> 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (((vertex % ( cols ) ) + 1 ) <= INT_MAX) ”
.

Definition city_neighbor_safety_wit_18_split_goal_2 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction <> 2)) (PreH2 : (direction <> 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((INT_MIN) <= ((vertex % ( cols ) ) + 1 )) ”
.

Definition city_neighbor_safety_wit_19 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction <> 2)) (PreH2 : (direction <> 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((vertex <> (INT_MIN)) \/ (cols <> (-1))) ”
  &&  “ (cols <> 0) ”
.

Definition city_neighbor_safety_wit_20 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (direction <> 2)) (PreH2 : (direction <> 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_neighbor_safety_wit_21 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) < cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ ((vertex + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + 1 )) ”
.

Definition city_neighbor_safety_wit_22 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) < cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_neighbor_safety_wit_23 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) >= cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition city_neighbor_safety_wit_24 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) >= cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_neighbor_return_wit_1 :=
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) >= cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  TT && emp 
|--
  “ ((-1) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < (rows * cols )) ”
  &&  emp
) \/
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) >= cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  TT && emp 
|--
  “ ((-1) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  emp
).

Definition city_neighbor_return_wit_1_split_goal_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) >= cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((-1) = (CityNeighbor (rows) (cols) (vertex) (direction)))
.

Definition city_neighbor_return_wit_2 :=
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) < cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  TT && emp 
|--
  “ ((vertex + 1 ) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= (vertex + 1 )) ”
  &&  “ ((vertex + 1 ) < (rows * cols )) ”
  &&  emp
) \/
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) < cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  TT && emp 
|--
  “ ((vertex + 1 ) < (rows * cols )) ”
  &&  “ ((vertex + 1 ) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  emp
).

Definition city_neighbor_return_wit_2_split_goal_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) < cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((vertex + 1 ) < (rows * cols ))
.

Definition city_neighbor_return_wit_2_split_goal_2 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (((vertex % ( cols ) ) + 1 ) < cols)) (PreH2 : (direction <> 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((vertex + 1 ) = (CityNeighbor (rows) (cols) (vertex) (direction)))
.

Definition city_neighbor_return_wit_3 :=
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) <= 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  TT && emp 
|--
  “ ((-1) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < (rows * cols )) ”
  &&  emp
) \/
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) <= 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  TT && emp 
|--
  “ ((-1) = (CityNeighbor (rows) (cols) (vertex) (2))) ”
  &&  emp
).

Definition city_neighbor_return_wit_3_split_goal_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) <= 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((-1) = (CityNeighbor (rows) (cols) (vertex) (2)))
.

Definition city_neighbor_return_wit_4 :=
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) > 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  TT && emp 
|--
  “ ((vertex - 1 ) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= (vertex - 1 )) ”
  &&  “ ((vertex - 1 ) < (rows * cols )) ”
  &&  emp
) \/
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) > 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  TT && emp 
|--
  “ ((vertex - 1 ) = (CityNeighbor (rows) (cols) (vertex) (2))) ”
  &&  emp
).

Definition city_neighbor_return_wit_4_split_goal_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex % ( cols ) ) > 0)) (PreH2 : (direction = 2)) (PreH3 : (direction <> 1)) (PreH4 : (direction <> 0)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (0 <= direction)) (PreH12 : (direction < 4)),
  ((vertex - 1 ) = (CityNeighbor (rows) (cols) (vertex) (2)))
.

Definition city_neighbor_return_wit_5 :=
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex + cols ) >= (rows * cols ))) (PreH2 : (direction = 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  TT && emp 
|--
  “ ((-1) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < (rows * cols )) ”
  &&  emp
) \/
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex + cols ) >= (rows * cols ))) (PreH2 : (direction = 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  TT && emp 
|--
  “ ((-1) = (CityNeighbor (rows) (cols) (vertex) (1))) ”
  &&  emp
).

Definition city_neighbor_return_wit_5_split_goal_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex + cols ) >= (rows * cols ))) (PreH2 : (direction = 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((-1) = (CityNeighbor (rows) (cols) (vertex) (1)))
.

Definition city_neighbor_return_wit_6 :=
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex + cols ) < (rows * cols ))) (PreH2 : (direction = 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  TT && emp 
|--
  “ ((vertex + cols ) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= (vertex + cols )) ”
  &&  “ ((vertex + cols ) < (rows * cols )) ”
  &&  emp
) \/
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex + cols ) < (rows * cols ))) (PreH2 : (direction = 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  TT && emp 
|--
  “ ((vertex + cols ) = (CityNeighbor (rows) (cols) (vertex) (1))) ”
  &&  emp
).

Definition city_neighbor_return_wit_6_split_goal_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : ((vertex + cols ) < (rows * cols ))) (PreH2 : (direction = 1)) (PreH3 : (direction <> 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < (rows * cols ))) (PreH10 : (0 <= direction)) (PreH11 : (direction < 4)),
  ((vertex + cols ) = (CityNeighbor (rows) (cols) (vertex) (1)))
.

Definition city_neighbor_return_wit_7 :=
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (vertex < cols)) (PreH2 : (direction = 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  TT && emp 
|--
  “ ((-1) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < (rows * cols )) ”
  &&  emp
) \/
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (vertex < cols)) (PreH2 : (direction = 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  TT && emp 
|--
  “ ((-1) = (CityNeighbor (rows) (cols) (vertex) (0))) ”
  &&  emp
).

Definition city_neighbor_return_wit_7_split_goal_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (vertex < cols)) (PreH2 : (direction = 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  ((-1) = (CityNeighbor (rows) (cols) (vertex) (0)))
.

Definition city_neighbor_return_wit_8 :=
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (vertex >= cols)) (PreH2 : (direction = 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  TT && emp 
|--
  “ ((vertex - cols ) = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= (vertex - cols )) ”
  &&  “ ((vertex - cols ) < (rows * cols )) ”
  &&  emp
) \/
(
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (vertex >= cols)) (PreH2 : (direction = 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  TT && emp 
|--
  “ ((vertex - cols ) = (CityNeighbor (rows) (cols) (vertex) (0))) ”
  &&  emp
).

Definition city_neighbor_return_wit_8_split_goal_1 :=
forall (vertex: Z) (direction: Z) (rows: Z) (cols: Z)  (PreH1 : (vertex >= cols)) (PreH2 : (direction = 0)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < (rows * cols ))) (PreH9 : (0 <= direction)) (PreH10 : (direction < 4)),
  ((vertex - cols ) = (CityNeighbor (rows) (cols) (vertex) (0)))
.

(*----- Function city_flood -----*)

Definition city_flood_safety_wit_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((( &( "cells" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition city_flood_safety_wit_2 :=
forall (h: (@list Z)) (mask: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((( &( "vertex" ) )) # Int  |->_)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_3 :=
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (vertex < cells)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_4 :=
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (vertex < cells)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (vertex) (0) (s)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ ((vertex + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + 1 )) ”
.

Definition city_flood_safety_wit_5 :=
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (vertex < cells)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (vertex) (0) (s)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_6 :=
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (vertex >= cells)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  ((( &( "tail" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_7 :=
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (vertex >= cells)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  ((( &( "source" ) )) # Int  |->_)
  **  ((( &( "tail" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_8 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (source < cols)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (vertex = cells)) (PreH9 : (0 <= source)) (PreH10 : (source <= cols)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= source)) (PreH13 : (CitySeeded mask s q cols source tail )),
  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_9 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) <> 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_10 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) <> 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (source) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (source) (1) (s)) )
  **  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
|--
  “ ((tail + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail + 1 )) ”
.

Definition city_flood_safety_wit_11 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) <> 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (source) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (source) (1) (s)) )
  **  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_12 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) <> 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (source) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (source) (1) (s)) )
  **  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  (IntArray.full height (rows * cols ) h )
|--
  “ ((source + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (source + 1 )) ”
.

Definition city_flood_safety_wit_13 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) <> 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (source) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (source) (1) (s)) )
  **  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  (IntArray.full height (rows * cols ) h )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_14 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) = 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((source + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (source + 1 )) ”
.

Definition city_flood_safety_wit_15 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) = 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_16 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (vertex = cells)) (PreH9 : (0 <= source)) (PreH10 : (source <= cols)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= source)) (PreH13 : (CitySeeded mask s q cols source tail )),
  ((( &( "head" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_17 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (head < tail)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex <= cells)) (PreH11 : (0 <= head)) (PreH12 : (head <= tail)) (PreH13 : (tail <= cells)) (PreH14 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "vertex" ) )) # Int  |-> (Znth head q 0))
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
|--
  “ ((head + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (head + 1 )) ”
.

Definition city_flood_safety_wit_18 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (head < tail)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex <= cells)) (PreH11 : (0 <= head)) (PreH12 : (head <= tail)) (PreH13 : (tail <= cells)) (PreH14 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "vertex" ) )) # Int  |-> (Znth head q 0))
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_19 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (head < tail)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex <= cells)) (PreH11 : (0 <= head)) (PreH12 : (head <= tail)) (PreH13 : (tail <= cells)) (PreH14 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  ((( &( "direction" ) )) # Int  |->_)
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "vertex" ) )) # Int  |-> (Znth head q 0))
  **  ((( &( "head" ) )) # Int  |-> (head + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_20 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH7 : (source = cols)) (PreH8 : (1 <= head)) (PreH9 : (head <= tail)) (PreH10 : (tail <= cells)) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (0 <= direction)) (PreH14 : (direction <= 4)) (PreH15 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH16 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition city_flood_safety_wit_21 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH2 : ((-1) <= retval)) (PreH3 : (retval < (rows * cols ))) (PreH4 : (direction < 4)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH11 : (source = cols)) (PreH12 : (1 <= head)) (PreH13 : (head <= tail)) (PreH14 : (tail <= cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (0 <= direction)) (PreH18 : (direction <= 4)) (PreH19 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH20 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_22 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH2 : (retval >= 0)) (PreH3 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH4 : ((-1) <= retval)) (PreH5 : (retval < (rows * cols ))) (PreH6 : (direction < 4)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (source = cols)) (PreH14 : (1 <= head)) (PreH15 : (head <= tail)) (PreH16 : (tail <= cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex < cells)) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_23 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (source = cols)) (PreH7 : (1 <= head)) (PreH8 : (head <= tail)) (PreH9 : (0 <= tail)) (PreH10 : (tail < cells)) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (0 <= direction)) (PreH14 : (direction < 4)) (PreH15 : (0 <= neighbor)) (PreH16 : (neighbor < cells)) (PreH17 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH18 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH19 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_24 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (source = cols)) (PreH7 : (1 <= head)) (PreH8 : (head <= tail)) (PreH9 : (0 <= tail)) (PreH10 : (tail < cells)) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (0 <= direction)) (PreH14 : (direction < 4)) (PreH15 : (0 <= neighbor)) (PreH16 : (neighbor < cells)) (PreH17 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH18 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH19 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (neighbor) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (neighbor) (1) (s)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
|--
  “ ((tail + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tail + 1 )) ”
.

Definition city_flood_safety_wit_25 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (source = cols)) (PreH7 : (1 <= head)) (PreH8 : (head <= tail)) (PreH9 : (0 <= tail)) (PreH10 : (tail < cells)) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (0 <= direction)) (PreH14 : (direction < 4)) (PreH15 : (0 <= neighbor)) (PreH16 : (neighbor < cells)) (PreH17 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH18 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH19 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (neighbor) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (neighbor) (1) (s)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_26 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (source = cols)) (PreH7 : (1 <= head)) (PreH8 : (head <= tail)) (PreH9 : (0 <= tail)) (PreH10 : (tail < cells)) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (0 <= direction)) (PreH14 : (direction < 4)) (PreH15 : (0 <= neighbor)) (PreH16 : (neighbor < cells)) (PreH17 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH18 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH19 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (neighbor) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (neighbor) (1) (s)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_flood_safety_wit_27 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (source = cols)) (PreH7 : (1 <= head)) (PreH8 : (head <= tail)) (PreH9 : (0 <= tail)) (PreH10 : (tail < cells)) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (0 <= direction)) (PreH14 : (direction < 4)) (PreH15 : (0 <= neighbor)) (PreH16 : (neighbor < cells)) (PreH17 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH18 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH19 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (neighbor) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (neighbor) (1) (s)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_28 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : ((Znth retval s 0) <> 0)) (PreH2 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH3 : (retval >= 0)) (PreH4 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH5 : ((-1) <= retval)) (PreH6 : (retval < (rows * cols ))) (PreH7 : (direction < 4)) (PreH8 : (1 <= rows)) (PreH9 : (rows <= 500)) (PreH10 : (1 <= cols)) (PreH11 : (cols <= 500)) (PreH12 : (cells = (rows * cols ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH14 : (source = cols)) (PreH15 : (1 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (0 <= vertex)) (PreH19 : (vertex < cells)) (PreH20 : (0 <= direction)) (PreH21 : (direction <= 4)) (PreH22 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH23 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_flood_safety_wit_29 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : ((Znth retval s 0) <> 0)) (PreH2 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH3 : (retval >= 0)) (PreH4 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH5 : ((-1) <= retval)) (PreH6 : (retval < (rows * cols ))) (PreH7 : (direction < 4)) (PreH8 : (1 <= rows)) (PreH9 : (rows <= 500)) (PreH10 : (1 <= cols)) (PreH11 : (cols <= 500)) (PreH12 : (cells = (rows * cols ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH14 : (source = cols)) (PreH15 : (1 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (0 <= vertex)) (PreH19 : (vertex < cells)) (PreH20 : (0 <= direction)) (PreH21 : (direction <= 4)) (PreH22 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH23 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_30 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH2 : (retval >= 0)) (PreH3 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH4 : ((-1) <= retval)) (PreH5 : (retval < (rows * cols ))) (PreH6 : (direction < 4)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (source = cols)) (PreH14 : (1 <= head)) (PreH15 : (head <= tail)) (PreH16 : (tail <= cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex < cells)) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_flood_safety_wit_31 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH2 : (retval >= 0)) (PreH3 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH4 : ((-1) <= retval)) (PreH5 : (retval < (rows * cols ))) (PreH6 : (direction < 4)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (source = cols)) (PreH14 : (1 <= head)) (PreH15 : (head <= tail)) (PreH16 : (tail <= cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex < cells)) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_32 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (1 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_flood_safety_wit_33 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (1 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_34 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (head >= tail)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex <= cells)) (PreH11 : (0 <= head)) (PreH12 : (head <= tail)) (PreH13 : (tail <= cells)) (PreH14 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  ((( &( "missing" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_35 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (head >= tail)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex <= cells)) (PreH11 : (0 <= head)) (PreH12 : (head <= tail)) (PreH13 : (tail <= cells)) (PreH14 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  ((( &( "column" ) )) # Int  |->_)
  **  ((( &( "missing" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_36 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (column < cols)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (head = tail)) (PreH10 : (0 <= tail)) (PreH11 : (tail <= cells)) (PreH12 : (0 <= vertex)) (PreH13 : (vertex <= cells)) (PreH14 : (0 <= column)) (PreH15 : (column <= cols)) (PreH16 : (0 <= missing)) (PreH17 : (missing <= column)) (PreH18 : (CityFloodResult h mask s rows cols column missing )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> missing)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (((cells - cols ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((cells - cols ) + column )) ”
.

Definition city_flood_safety_wit_37 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (column < cols)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (head = tail)) (PreH10 : (0 <= tail)) (PreH11 : (tail <= cells)) (PreH12 : (0 <= vertex)) (PreH13 : (vertex <= cells)) (PreH14 : (0 <= column)) (PreH15 : (column <= cols)) (PreH16 : (0 <= missing)) (PreH17 : (missing <= column)) (PreH18 : (CityFloodResult h mask s rows cols column missing )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> missing)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((cells - cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cells - cols )) ”
.

Definition city_flood_safety_wit_38 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (column < cols)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (head = tail)) (PreH10 : (0 <= tail)) (PreH11 : (tail <= cells)) (PreH12 : (0 <= vertex)) (PreH13 : (vertex <= cells)) (PreH14 : (0 <= column)) (PreH15 : (column <= cols)) (PreH16 : (0 <= missing)) (PreH17 : (missing <= column)) (PreH18 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full seen (rows * cols ) s )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> missing)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_flood_safety_wit_39 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth ((cells - cols ) + column ) s 0) = 0)) (PreH2 : (column < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (source = cols)) (PreH10 : (head = tail)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= column)) (PreH16 : (column <= cols)) (PreH17 : (0 <= missing)) (PreH18 : (missing <= column)) (PreH19 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full seen (rows * cols ) s )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> missing)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((missing + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (missing + 1 )) ”
.

Definition city_flood_safety_wit_40 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth ((cells - cols ) + column ) s 0) = 0)) (PreH2 : (column < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (source = cols)) (PreH10 : (head = tail)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= column)) (PreH16 : (column <= cols)) (PreH17 : (0 <= missing)) (PreH18 : (missing <= column)) (PreH19 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full seen (rows * cols ) s )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> missing)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_41 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth ((cells - cols ) + column ) s 0) = 0)) (PreH2 : (column < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (source = cols)) (PreH10 : (head = tail)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= column)) (PreH16 : (column <= cols)) (PreH17 : (0 <= missing)) (PreH18 : (missing <= column)) (PreH19 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full seen (rows * cols ) s )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> (missing + 1 ))
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition city_flood_safety_wit_42 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth ((cells - cols ) + column ) s 0) = 0)) (PreH2 : (column < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (source = cols)) (PreH10 : (head = tail)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= column)) (PreH16 : (column <= cols)) (PreH17 : (0 <= missing)) (PreH18 : (missing <= column)) (PreH19 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full seen (rows * cols ) s )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> (missing + 1 ))
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_safety_wit_43 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth ((cells - cols ) + column ) s 0) <> 0)) (PreH2 : (column < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (source = cols)) (PreH10 : (head = tail)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= column)) (PreH16 : (column <= cols)) (PreH17 : (0 <= missing)) (PreH18 : (missing <= column)) (PreH19 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full seen (rows * cols ) s )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> missing)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition city_flood_safety_wit_44 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth ((cells - cols ) + column ) s 0) <> 0)) (PreH2 : (column < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (source = cols)) (PreH10 : (head = tail)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= column)) (PreH16 : (column <= cols)) (PreH17 : (0 <= missing)) (PreH18 : (missing <= column)) (PreH19 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full seen (rows * cols ) s )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> missing)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_flood_entail_wit_1 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((( &( "vertex" ) )) # Int  |-> 0)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  EX (cells: Z)  (vertex: Z)  (s: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= cells) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0)) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q0 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (rows: Z) (cols: Z)  (PreH1 : (((@Zlength Z) (q0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (s0) (0)) = 0)) ”
  &&  emp
).

Definition city_flood_entail_wit_1_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (rows: Z) (cols: Z)  (PreH1 : (((@Zlength Z) (q0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (s0) (0)) = 0))
.

Definition city_flood_entail_wit_2 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (vertex < cells)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (vertex) (0) (s)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> (vertex + 1 ))
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  EX (cells_2: Z)  (vertex_2: Z)  (s_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 <= cells_2) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < vertex_2)) -> (((@Znth Z) (i) (s_2) (0)) = 0)) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q0 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (((@Zlength Z) (q0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (vertex) (0) (s)))) = (rows * cols ))) (PreH5 : (vertex < cells)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (0 <= vertex)) (PreH13 : (vertex <= cells)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < (vertex + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (vertex) (0) (s))) (0)) = 0)) ”
  &&  emp
).

Definition city_flood_entail_wit_2_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (((@Zlength Z) (q0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (vertex) (0) (s)))) = (rows * cols ))) (PreH5 : (vertex < cells)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (0 <= vertex)) (PreH13 : (vertex <= cells)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  forall (i : Z), (((0 <= i) /\ (i < (vertex + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (vertex) (0) (s))) (0)) = 0))
.

Definition city_flood_entail_wit_3 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (vertex >= cells)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  ((( &( "source" ) )) # Int  |-> 0)
  **  ((( &( "tail" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  EX (cells_2: Z)  (vertex_2: Z)  (source: Z)  (tail: Z)  (s_2: (@list Z))  (q: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (vertex_2 = cells_2) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (0 <= tail) ”
  &&  “ (tail <= source) ”
  &&  “ (CitySeeded mask s_2 q cols source tail ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (((@Zlength Z) (q0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (vertex >= cells)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (0 <= vertex)) (PreH13 : (vertex <= cells)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  TT && emp 
|--
  “ (CitySeeded mask s q0 cols 0 0 ) ”
  &&  emp
).

Definition city_flood_entail_wit_3_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (((@Zlength Z) (q0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (vertex >= cells)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (0 <= vertex)) (PreH13 : (vertex <= cells)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  (CitySeeded mask s q0 cols 0 0 )
.

Definition city_flood_entail_wit_4_1 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) <> 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (source) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (source) (1) (s)) )
  **  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> (source + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  (IntArray.full height (rows * cols ) h )
|--
  EX (cells_2: Z)  (vertex_2: Z)  (source_2: Z)  (tail_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (vertex_2 = cells_2) ”
  &&  “ (0 <= source_2) ”
  &&  “ (source_2 <= cols) ”
  &&  “ (0 <= tail_2) ”
  &&  “ (tail_2 <= source_2) ”
  &&  “ (CitySeeded mask s_2 q_2 cols source_2 tail_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (source) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (source) (q)))) = (rows * cols ))) (PreH5 : ((Znth source mask 0) <> 0)) (PreH6 : (source < cols)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (vertex = cells)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (0 <= tail)) (PreH17 : (tail <= source)) (PreH18 : (CitySeeded mask s q cols source tail )),
  TT && emp 
|--
  “ (CitySeeded mask ((@replace_Znth Z) (source) (1) (s)) ((@replace_Znth Z) (tail) (source) (q)) cols (source + 1 ) (tail + 1 ) ) ”
  &&  emp
).

Definition city_flood_entail_wit_4_1_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (source) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (source) (q)))) = (rows * cols ))) (PreH5 : ((Znth source mask 0) <> 0)) (PreH6 : (source < cols)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (vertex = cells)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (0 <= tail)) (PreH17 : (tail <= source)) (PreH18 : (CitySeeded mask s q cols source tail )),
  (CitySeeded mask ((@replace_Znth Z) (source) (1) (s)) ((@replace_Znth Z) (tail) (source) (q)) cols (source + 1 ) (tail + 1 ) )
.

Definition city_flood_entail_wit_4_2 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) = 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> (source + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (cells_2: Z)  (vertex_2: Z)  (source_2: Z)  (tail_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (vertex_2 = cells_2) ”
  &&  “ (0 <= source_2) ”
  &&  “ (source_2 <= cols) ”
  &&  “ (0 <= tail_2) ”
  &&  “ (tail_2 <= source_2) ”
  &&  “ (CitySeeded mask s_2 q_2 cols source_2 tail_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (mask)) = cols)) (PreH5 : ((Znth source mask 0) = 0)) (PreH6 : (source < cols)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (vertex = cells)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (0 <= tail)) (PreH17 : (tail <= source)) (PreH18 : (CitySeeded mask s q cols source tail )),
  TT && emp 
|--
  “ (CitySeeded mask s q cols (source + 1 ) tail ) ”
  &&  emp
).

Definition city_flood_entail_wit_4_2_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (mask)) = cols)) (PreH5 : ((Znth source mask 0) = 0)) (PreH6 : (source < cols)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (vertex = cells)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (0 <= tail)) (PreH17 : (tail <= source)) (PreH18 : (CitySeeded mask s q cols source tail )),
  (CitySeeded mask s q cols (source + 1 ) tail )
.

Definition city_flood_entail_wit_5 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (vertex = cells)) (PreH9 : (0 <= source)) (PreH10 : (source <= cols)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= source)) (PreH13 : (CitySeeded mask s q cols source tail )),
  ((( &( "head" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (cells_2: Z)  (source_2: Z)  (vertex_2: Z)  (head: Z)  (tail_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 <= cells_2) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (CityFloodProgress h mask s_2 q_2 rows cols head tail_2 (-1) 0 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (source >= cols)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (vertex = cells)) (PreH13 : (0 <= source)) (PreH14 : (source <= cols)) (PreH15 : (0 <= tail)) (PreH16 : (tail <= source)) (PreH17 : (CitySeeded mask s q cols source tail )),
  TT && emp 
|--
  “ (CityFloodProgress h mask s q rows cols 0 tail (-1) 0 ) ”
  &&  emp
).

Definition city_flood_entail_wit_5_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (source >= cols)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (vertex = cells)) (PreH13 : (0 <= source)) (PreH14 : (source <= cols)) (PreH15 : (0 <= tail)) (PreH16 : (tail <= source)) (PreH17 : (CitySeeded mask s q cols source tail )),
  (CityFloodProgress h mask s q rows cols 0 tail (-1) 0 )
.

Definition city_flood_entail_wit_6 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (head < tail)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex <= cells)) (PreH11 : (0 <= head)) (PreH12 : (head <= tail)) (PreH13 : (tail <= cells)) (PreH14 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  ((( &( "direction" ) )) # Int  |-> 0)
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "vertex" ) )) # Int  |-> (Znth head q 0))
  **  ((( &( "head" ) )) # Int  |-> (head + 1 ))
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
|--
  EX (cells_2: Z)  (source_2: Z)  (head_2: Z)  (tail_2: Z)  (vertex_2: Z)  (direction: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (1 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 < cells_2) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (vertex_2 = ((@Znth Z) ((head_2 - 1 )) (q_2) (0))) ”
  &&  “ (CityFloodProgress h mask s_2 q_2 rows cols (head_2 - 1 ) tail_2 vertex_2 direction ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH5 : (head < tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  TT && emp 
|--
  “ (CityFloodProgress h mask s q rows cols ((head + 1 ) - 1 ) tail ((@Znth Z) (((head + 1 ) - 1 )) (q) (0)) 0 ) ”
  &&  “ (((@Znth Z) (((head + 1 ) - 1 )) (q) (0)) < (rows * cols )) ”
  &&  “ (0 <= ((@Znth Z) (((head + 1 ) - 1 )) (q) (0))) ”
  &&  “ ((Znth head q 0) = ((@Znth Z) (((head + 1 ) - 1 )) (q) (0))) ”
  &&  “ ((Znth head q 0) = ((@Znth Z) (((head + 1 ) - 1 )) (q) (0))) ”
  &&  “ ((Znth head q 0) = ((@Znth Z) (((head + 1 ) - 1 )) (q) (0))) ”
  &&  “ ((Znth head q 0) = ((@Znth Z) (((head + 1 ) - 1 )) (q) (0))) ”
  &&  emp
).

Definition city_flood_entail_wit_6_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH5 : (head < tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  (CityFloodProgress h mask s q rows cols ((head + 1 ) - 1 ) tail ((@Znth Z) (((head + 1 ) - 1 )) (q) (0)) 0 )
.

Definition city_flood_entail_wit_6_split_goal_2 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH5 : (head < tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  (((@Znth Z) (((head + 1 ) - 1 )) (q) (0)) < (rows * cols ))
.

Definition city_flood_entail_wit_6_split_goal_3 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH5 : (head < tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  (0 <= ((@Znth Z) (((head + 1 ) - 1 )) (q) (0)))
.

Definition city_flood_entail_wit_6_split_goal_4 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH5 : (head < tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  ((Znth head q 0) = ((@Znth Z) (((head + 1 ) - 1 )) (q) (0)))
.

Definition city_flood_entail_wit_6_split_goal_5 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH5 : (head < tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  ((Znth head q 0) = ((@Znth Z) (((head + 1 ) - 1 )) (q) (0)))
.

Definition city_flood_entail_wit_6_split_goal_6 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH5 : (head < tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  ((Znth head q 0) = ((@Znth Z) (((head + 1 ) - 1 )) (q) (0)))
.

Definition city_flood_entail_wit_6_split_goal_7 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH5 : (head < tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  ((Znth head q 0) = ((@Znth Z) (((head + 1 ) - 1 )) (q) (0)))
.

Definition city_flood_entail_wit_7 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : ((Znth retval s 0) = 0)) (PreH2 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH3 : (retval >= 0)) (PreH4 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH5 : ((-1) <= retval)) (PreH6 : (retval < (rows * cols ))) (PreH7 : (direction < 4)) (PreH8 : (1 <= rows)) (PreH9 : (rows <= 500)) (PreH10 : (1 <= cols)) (PreH11 : (cols <= 500)) (PreH12 : (cells = (rows * cols ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH14 : (source = cols)) (PreH15 : (1 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (0 <= vertex)) (PreH19 : (vertex < cells)) (PreH20 : (0 <= direction)) (PreH21 : (direction <= 4)) (PreH22 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH23 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (s_2: (@list Z))  (q_2: (@list Z))  (cells_2: Z)  (source_2: Z)  (head_2: Z)  (tail_2: Z)  (vertex_2: Z)  (direction_2: Z)  (neighbor: Z) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (source_2 = cols) ”
  &&  “ (1 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (0 <= tail_2) ”
  &&  “ (tail_2 < cells_2) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 < cells_2) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 < 4) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < cells_2) ”
  &&  “ (neighbor = (CityNeighbor (rows) (cols) (vertex_2) (direction_2))) ”
  &&  “ (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex_2) (h) (0))) ”
  &&  “ (((@Znth Z) (neighbor) (s_2) (0)) = 0) ”
  &&  “ (vertex_2 = ((@Znth Z) ((head_2 - 1 )) (q_2) (0))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (CityFloodProgress h mask s_2 q_2 rows cols (head_2 - 1 ) tail_2 vertex_2 direction_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  TT && emp 
|--
  “ (((@Znth Z) ((CityNeighbor (rows) (cols) (vertex) (direction))) (s) (0)) = 0) ”
  &&  “ (((@Znth Z) ((CityNeighbor (rows) (cols) (vertex) (direction))) (h) (0)) < ((@Znth Z) (vertex) (h) (0))) ”
  &&  “ ((CityNeighbor (rows) (cols) (vertex) (direction)) < (rows * cols )) ”
  &&  “ (0 <= (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ (tail < (rows * cols )) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  emp
).

Definition city_flood_entail_wit_7_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (((@Znth Z) ((CityNeighbor (rows) (cols) (vertex) (direction))) (s) (0)) = 0)
.

Definition city_flood_entail_wit_7_split_goal_2 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (((@Znth Z) ((CityNeighbor (rows) (cols) (vertex) (direction))) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))
.

Definition city_flood_entail_wit_7_split_goal_3 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  ((CityNeighbor (rows) (cols) (vertex) (direction)) < (rows * cols ))
.

Definition city_flood_entail_wit_7_split_goal_4 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (0 <= (CityNeighbor (rows) (cols) (vertex) (direction)))
.

Definition city_flood_entail_wit_7_split_goal_5 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (tail < (rows * cols ))
.

Definition city_flood_entail_wit_7_split_goal_6 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))
.

Definition city_flood_entail_wit_7_split_goal_7 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))
.

Definition city_flood_entail_wit_7_split_goal_8 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))
.

Definition city_flood_entail_wit_7_split_goal_9 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))
.

Definition city_flood_entail_wit_7_split_goal_10 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))
.

Definition city_flood_entail_wit_7_split_goal_11 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) = 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))
.

Definition city_flood_entail_wit_8_1 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (source = cols)) (PreH7 : (1 <= head)) (PreH8 : (head <= tail)) (PreH9 : (0 <= tail)) (PreH10 : (tail < cells)) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (0 <= direction)) (PreH14 : (direction < 4)) (PreH15 : (0 <= neighbor)) (PreH16 : (neighbor < cells)) (PreH17 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH18 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH19 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full queue (rows * cols ) ((@replace_Znth Z) (tail) (neighbor) (q)) )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (neighbor) (1) (s)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> (tail + 1 ))
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
|--
  EX (cells_2: Z)  (source_2: Z)  (head_2: Z)  (tail_2: Z)  (vertex_2: Z)  (direction_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (1 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 < cells_2) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (vertex_2 = ((@Znth Z) ((head_2 - 1 )) (q_2) (0))) ”
  &&  “ (CityFloodProgress h mask s_2 q_2 rows cols (head_2 - 1 ) tail_2 vertex_2 direction_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (neighbor) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (neighbor) (q)))) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : (source = cols)) (PreH11 : (1 <= head)) (PreH12 : (head <= tail)) (PreH13 : (0 <= tail)) (PreH14 : (tail < cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (0 <= direction)) (PreH18 : (direction < 4)) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < cells)) (PreH21 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH22 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH23 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  TT && emp 
|--
  “ (CityFloodProgress h mask ((@replace_Znth Z) (neighbor) (1) (s)) ((@replace_Znth Z) (tail) (neighbor) (q)) rows cols (head - 1 ) (tail + 1 ) ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0)) (direction + 1 ) ) ”
  &&  “ (((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0)) < (rows * cols )) ”
  &&  “ (0 <= ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0))) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0))) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0))) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0))) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0))) ”
  &&  emp
).

Definition city_flood_entail_wit_8_1_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (neighbor) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (neighbor) (q)))) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : (source = cols)) (PreH11 : (1 <= head)) (PreH12 : (head <= tail)) (PreH13 : (0 <= tail)) (PreH14 : (tail < cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (0 <= direction)) (PreH18 : (direction < 4)) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < cells)) (PreH21 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH22 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH23 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (CityFloodProgress h mask ((@replace_Znth Z) (neighbor) (1) (s)) ((@replace_Znth Z) (tail) (neighbor) (q)) rows cols (head - 1 ) (tail + 1 ) ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0)) (direction + 1 ) )
.

Definition city_flood_entail_wit_8_1_split_goal_2 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (neighbor) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (neighbor) (q)))) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : (source = cols)) (PreH11 : (1 <= head)) (PreH12 : (head <= tail)) (PreH13 : (0 <= tail)) (PreH14 : (tail < cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (0 <= direction)) (PreH18 : (direction < 4)) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < cells)) (PreH21 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH22 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH23 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0)) < (rows * cols ))
.

Definition city_flood_entail_wit_8_1_split_goal_3 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (neighbor) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (neighbor) (q)))) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : (source = cols)) (PreH11 : (1 <= head)) (PreH12 : (head <= tail)) (PreH13 : (0 <= tail)) (PreH14 : (tail < cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (0 <= direction)) (PreH18 : (direction < 4)) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < cells)) (PreH21 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH22 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH23 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (0 <= ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0)))
.

Definition city_flood_entail_wit_8_1_split_goal_4 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (neighbor) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (neighbor) (q)))) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : (source = cols)) (PreH11 : (1 <= head)) (PreH12 : (head <= tail)) (PreH13 : (0 <= tail)) (PreH14 : (tail < cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (0 <= direction)) (PreH18 : (direction < 4)) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < cells)) (PreH21 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH22 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH23 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (vertex = ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0)))
.

Definition city_flood_entail_wit_8_1_split_goal_5 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (neighbor) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (neighbor) (q)))) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : (source = cols)) (PreH11 : (1 <= head)) (PreH12 : (head <= tail)) (PreH13 : (0 <= tail)) (PreH14 : (tail < cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (0 <= direction)) (PreH18 : (direction < 4)) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < cells)) (PreH21 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH22 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH23 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (vertex = ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0)))
.

Definition city_flood_entail_wit_8_1_split_goal_6 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (neighbor) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (neighbor) (q)))) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : (source = cols)) (PreH11 : (1 <= head)) (PreH12 : (head <= tail)) (PreH13 : (0 <= tail)) (PreH14 : (tail < cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (0 <= direction)) (PreH18 : (direction < 4)) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < cells)) (PreH21 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH22 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH23 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (vertex = ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0)))
.

Definition city_flood_entail_wit_8_1_split_goal_7 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (neighbor) (1) (s)))) = (rows * cols ))) (PreH4 : (((@Zlength Z) (((@replace_Znth Z) (tail) (neighbor) (q)))) = (rows * cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : (source = cols)) (PreH11 : (1 <= head)) (PreH12 : (head <= tail)) (PreH13 : (0 <= tail)) (PreH14 : (tail < cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (0 <= direction)) (PreH18 : (direction < 4)) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < cells)) (PreH21 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH22 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH23 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (vertex = ((@Znth Z) ((head - 1 )) (((@replace_Znth Z) (tail) (neighbor) (q))) (0)))
.

Definition city_flood_entail_wit_8_2 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : ((Znth retval s 0) <> 0)) (PreH2 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH3 : (retval >= 0)) (PreH4 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH5 : ((-1) <= retval)) (PreH6 : (retval < (rows * cols ))) (PreH7 : (direction < 4)) (PreH8 : (1 <= rows)) (PreH9 : (rows <= 500)) (PreH10 : (1 <= cols)) (PreH11 : (cols <= 500)) (PreH12 : (cells = (rows * cols ))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH14 : (source = cols)) (PreH15 : (1 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (0 <= vertex)) (PreH19 : (vertex < cells)) (PreH20 : (0 <= direction)) (PreH21 : (direction <= 4)) (PreH22 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH23 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (cells_2: Z)  (source_2: Z)  (head_2: Z)  (tail_2: Z)  (vertex_2: Z)  (direction_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (1 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 < cells_2) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (vertex_2 = ((@Znth Z) ((head_2 - 1 )) (q_2) (0))) ”
  &&  “ (CityFloodProgress h mask s_2 q_2 rows cols (head_2 - 1 ) tail_2 vertex_2 direction_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) <> 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  TT && emp 
|--
  “ (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex (direction + 1 ) ) ”
  &&  emp
).

Definition city_flood_entail_wit_8_2_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth retval s 0) <> 0)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : (source = cols)) (PreH19 : (1 <= head)) (PreH20 : (head <= tail)) (PreH21 : (tail <= cells)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex < cells)) (PreH24 : (0 <= direction)) (PreH25 : (direction <= 4)) (PreH26 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH27 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex (direction + 1 ) )
.

Definition city_flood_entail_wit_8_3 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH2 : (retval >= 0)) (PreH3 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH4 : ((-1) <= retval)) (PreH5 : (retval < (rows * cols ))) (PreH6 : (direction < 4)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (source = cols)) (PreH14 : (1 <= head)) (PreH15 : (head <= tail)) (PreH16 : (tail <= cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex < cells)) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full height (rows * cols ) h )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (cells_2: Z)  (source_2: Z)  (head_2: Z)  (tail_2: Z)  (vertex_2: Z)  (direction_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (1 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 < cells_2) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (vertex_2 = ((@Znth Z) ((head_2 - 1 )) (q_2) (0))) ”
  &&  “ (CityFloodProgress h mask s_2 q_2 rows cols (head_2 - 1 ) tail_2 vertex_2 direction_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH6 : (retval >= 0)) (PreH7 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH8 : ((-1) <= retval)) (PreH9 : (retval < (rows * cols ))) (PreH10 : (direction < 4)) (PreH11 : (1 <= rows)) (PreH12 : (rows <= 500)) (PreH13 : (1 <= cols)) (PreH14 : (cols <= 500)) (PreH15 : (cells = (rows * cols ))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH17 : (source = cols)) (PreH18 : (1 <= head)) (PreH19 : (head <= tail)) (PreH20 : (tail <= cells)) (PreH21 : (0 <= vertex)) (PreH22 : (vertex < cells)) (PreH23 : (0 <= direction)) (PreH24 : (direction <= 4)) (PreH25 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  TT && emp 
|--
  “ (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex (direction + 1 ) ) ”
  &&  emp
).

Definition city_flood_entail_wit_8_3_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH6 : (retval >= 0)) (PreH7 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH8 : ((-1) <= retval)) (PreH9 : (retval < (rows * cols ))) (PreH10 : (direction < 4)) (PreH11 : (1 <= rows)) (PreH12 : (rows <= 500)) (PreH13 : (1 <= cols)) (PreH14 : (cols <= 500)) (PreH15 : (cells = (rows * cols ))) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH17 : (source = cols)) (PreH18 : (1 <= head)) (PreH19 : (head <= tail)) (PreH20 : (tail <= cells)) (PreH21 : (0 <= vertex)) (PreH22 : (vertex < cells)) (PreH23 : (0 <= direction)) (PreH24 : (direction <= 4)) (PreH25 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH26 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex (direction + 1 ) )
.

Definition city_flood_entail_wit_8_4 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (1 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (cells_2: Z)  (source_2: Z)  (head_2: Z)  (tail_2: Z)  (vertex_2: Z)  (direction_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (1 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 < cells_2) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (vertex_2 = ((@Znth Z) ((head_2 - 1 )) (q_2) (0))) ”
  &&  “ (CityFloodProgress h mask s_2 q_2 rows cols (head_2 - 1 ) tail_2 vertex_2 direction_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (retval < 0)) (PreH6 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH7 : ((-1) <= retval)) (PreH8 : (retval < (rows * cols ))) (PreH9 : (direction < 4)) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : (cells = (rows * cols ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH16 : (source = cols)) (PreH17 : (1 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= cells)) (PreH20 : (0 <= vertex)) (PreH21 : (vertex < cells)) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  TT && emp 
|--
  “ (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex (direction + 1 ) ) ”
  &&  emp
).

Definition city_flood_entail_wit_8_4_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (retval < 0)) (PreH6 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH7 : ((-1) <= retval)) (PreH8 : (retval < (rows * cols ))) (PreH9 : (direction < 4)) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : (cells = (rows * cols ))) (PreH15 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH16 : (source = cols)) (PreH17 : (1 <= head)) (PreH18 : (head <= tail)) (PreH19 : (tail <= cells)) (PreH20 : (0 <= vertex)) (PreH21 : (vertex < cells)) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH25 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex (direction + 1 ) )
.

Definition city_flood_entail_wit_9 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (direction >= 4)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (1 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= cells)) (PreH12 : (0 <= vertex)) (PreH13 : (vertex < cells)) (PreH14 : (0 <= direction)) (PreH15 : (direction <= 4)) (PreH16 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH17 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (cells_2: Z)  (source_2: Z)  (vertex_2: Z)  (head_2: Z)  (tail_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 <= cells_2) ”
  &&  “ (0 <= head_2) ”
  &&  “ (head_2 <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (CityFloodProgress h mask s_2 q_2 rows cols head_2 tail_2 (-1) 0 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (direction >= 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (1 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  TT && emp 
|--
  “ (CityFloodProgress h mask s q rows cols head tail (-1) 0 ) ”
  &&  emp
).

Definition city_flood_entail_wit_9_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (direction >= 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (1 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (CityFloodProgress h mask s q rows cols head tail (-1) 0 )
.

Definition city_flood_entail_wit_10 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (head >= tail)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex <= cells)) (PreH11 : (0 <= head)) (PreH12 : (head <= tail)) (PreH13 : (tail <= cells)) (PreH14 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  ((( &( "column" ) )) # Int  |-> 0)
  **  ((( &( "missing" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (cells_2: Z)  (source_2: Z)  (head_2: Z)  (tail_2: Z)  (vertex_2: Z)  (column: Z)  (missing: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (head_2 = tail_2) ”
  &&  “ (0 <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 <= cells_2) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= cols) ”
  &&  “ (0 <= missing) ”
  &&  “ (missing <= column) ”
  &&  “ (CityFloodResult h mask s_2 rows cols column missing ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "missing" ) )) # Int  |-> missing)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (head >= tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  TT && emp 
|--
  “ (CityFloodResult h mask s rows cols 0 0 ) ”
  &&  emp
).

Definition city_flood_entail_wit_10_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (head >= tail)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= head)) (PreH16 : (head <= tail)) (PreH17 : (tail <= cells)) (PreH18 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  (CityFloodResult h mask s rows cols 0 0 )
.

Definition city_flood_entail_wit_11_1 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth ((cells - cols ) + column ) s 0) = 0)) (PreH2 : (column < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (source = cols)) (PreH10 : (head = tail)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= column)) (PreH16 : (column <= cols)) (PreH17 : (0 <= missing)) (PreH18 : (missing <= column)) (PreH19 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full seen (rows * cols ) s )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> (column + 1 ))
  **  ((( &( "missing" ) )) # Int  |-> (missing + 1 ))
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (cells_2: Z)  (source_2: Z)  (head_2: Z)  (tail_2: Z)  (vertex_2: Z)  (column_2: Z)  (missing_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (head_2 = tail_2) ”
  &&  “ (0 <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 <= cells_2) ”
  &&  “ (0 <= column_2) ”
  &&  “ (column_2 <= cols) ”
  &&  “ (0 <= missing_2) ”
  &&  “ (missing_2 <= column_2) ”
  &&  “ (CityFloodResult h mask s_2 rows cols column_2 missing_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "column" ) )) # Int  |-> column_2)
  **  ((( &( "missing" ) )) # Int  |-> missing_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth ((cells - cols ) + column ) s 0) = 0)) (PreH6 : (column < cols)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (source = cols)) (PreH14 : (head = tail)) (PreH15 : (0 <= tail)) (PreH16 : (tail <= cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= cells)) (PreH19 : (0 <= column)) (PreH20 : (column <= cols)) (PreH21 : (0 <= missing)) (PreH22 : (missing <= column)) (PreH23 : (CityFloodResult h mask s rows cols column missing )),
  TT && emp 
|--
  “ (CityFloodResult h mask s rows cols (column + 1 ) (missing + 1 ) ) ”
  &&  emp
).

Definition city_flood_entail_wit_11_1_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth ((cells - cols ) + column ) s 0) = 0)) (PreH6 : (column < cols)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (source = cols)) (PreH14 : (head = tail)) (PreH15 : (0 <= tail)) (PreH16 : (tail <= cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= cells)) (PreH19 : (0 <= column)) (PreH20 : (column <= cols)) (PreH21 : (0 <= missing)) (PreH22 : (missing <= column)) (PreH23 : (CityFloodResult h mask s rows cols column missing )),
  (CityFloodResult h mask s rows cols (column + 1 ) (missing + 1 ) )
.

Definition city_flood_entail_wit_11_2 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth ((cells - cols ) + column ) s 0) <> 0)) (PreH2 : (column < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (source = cols)) (PreH10 : (head = tail)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex <= cells)) (PreH15 : (0 <= column)) (PreH16 : (column <= cols)) (PreH17 : (0 <= missing)) (PreH18 : (missing <= column)) (PreH19 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full seen (rows * cols ) s )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "head" ) )) # Int  |-> head)
  **  ((( &( "tail" ) )) # Int  |-> tail)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "column" ) )) # Int  |-> (column + 1 ))
  **  ((( &( "missing" ) )) # Int  |-> missing)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (cells_2: Z)  (source_2: Z)  (head_2: Z)  (tail_2: Z)  (vertex_2: Z)  (column_2: Z)  (missing_2: Z)  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source_2 = cols) ”
  &&  “ (head_2 = tail_2) ”
  &&  “ (0 <= tail_2) ”
  &&  “ (tail_2 <= cells_2) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 <= cells_2) ”
  &&  “ (0 <= column_2) ”
  &&  “ (column_2 <= cols) ”
  &&  “ (0 <= missing_2) ”
  &&  “ (missing_2 <= column_2) ”
  &&  “ (CityFloodResult h mask s_2 rows cols column_2 missing_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "head" ) )) # Int  |-> head_2)
  **  ((( &( "tail" ) )) # Int  |-> tail_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "column" ) )) # Int  |-> column_2)
  **  ((( &( "missing" ) )) # Int  |-> missing_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth ((cells - cols ) + column ) s 0) <> 0)) (PreH6 : (column < cols)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (source = cols)) (PreH14 : (head = tail)) (PreH15 : (0 <= tail)) (PreH16 : (tail <= cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= cells)) (PreH19 : (0 <= column)) (PreH20 : (column <= cols)) (PreH21 : (0 <= missing)) (PreH22 : (missing <= column)) (PreH23 : (CityFloodResult h mask s rows cols column missing )),
  TT && emp 
|--
  “ (CityFloodResult h mask s rows cols (column + 1 ) missing ) ”
  &&  emp
).

Definition city_flood_entail_wit_11_2_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (mask)) = cols)) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH5 : ((Znth ((cells - cols ) + column ) s 0) <> 0)) (PreH6 : (column < cols)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (source = cols)) (PreH14 : (head = tail)) (PreH15 : (0 <= tail)) (PreH16 : (tail <= cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= cells)) (PreH19 : (0 <= column)) (PreH20 : (column <= cols)) (PreH21 : (0 <= missing)) (PreH22 : (missing <= column)) (PreH23 : (CityFloodResult h mask s rows cols column missing )),
  (CityFloodResult h mask s rows cols (column + 1 ) missing )
.

Definition city_flood_return_wit_1 :=
(
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (column >= cols)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (head = tail)) (PreH10 : (0 <= tail)) (PreH11 : (tail <= cells)) (PreH12 : (0 <= vertex)) (PreH13 : (vertex <= cells)) (PreH14 : (0 <= column)) (PreH15 : (column <= cols)) (PreH16 : (0 <= missing)) (PreH17 : (missing <= column)) (PreH18 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (0 <= missing) ”
  &&  “ (missing <= cols) ”
  &&  “ (CityFloodResult h mask s_2 rows cols cols missing ) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
) \/
(
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (column >= cols)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (head = tail)) (PreH14 : (0 <= tail)) (PreH15 : (tail <= cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex <= cells)) (PreH18 : (0 <= column)) (PreH19 : (column <= cols)) (PreH20 : (0 <= missing)) (PreH21 : (missing <= column)) (PreH22 : (CityFloodResult h mask s rows cols column missing )),
  TT && emp 
|--
  “ (CityFloodResult h mask s rows cols cols missing ) ”
  &&  emp
).

Definition city_flood_return_wit_1_split_goal_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (rows: Z) (cols: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (column >= cols)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (head = tail)) (PreH14 : (0 <= tail)) (PreH15 : (tail <= cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex <= cells)) (PreH18 : (0 <= column)) (PreH19 : (column <= cols)) (PreH20 : (0 <= missing)) (PreH21 : (missing <= column)) (PreH22 : (CityFloodResult h mask s rows cols column missing )),
  (CityFloodResult h mask s rows cols cols missing )
.

Definition city_flood_partial_solve_wit_1 :=
forall (h: (@list Z)) (mask: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (s: (@list Z))  (PreH1 : (vertex < cells)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ (vertex < cells) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= cells) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < vertex)) -> (((@Znth Z) (i) (s) (0)) = 0)) ”
  &&  (((seen + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i seen vertex 0 (rows * cols ) s )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q0 )
.

Definition city_flood_partial_solve_wit_2 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (source < cols)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (vertex = cells)) (PreH9 : (0 <= source)) (PreH10 : (source <= cols)) (PreH11 : (0 <= tail)) (PreH12 : (tail <= source)) (PreH13 : (CitySeeded mask s q cols source tail )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (source < cols) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (vertex = cells) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (0 <= tail) ”
  &&  “ (tail <= source) ”
  &&  “ (CitySeeded mask s q cols source tail ) ”
  &&  (((selected + (source * sizeof(INT)))) # Int  |-> (Znth source mask 0))
  **  (IntArray.missing_i selected source 0 cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_flood_partial_solve_wit_3 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) <> 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((Znth source mask 0) <> 0) ”
  &&  “ (source < cols) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (vertex = cells) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (0 <= tail) ”
  &&  “ (tail <= source) ”
  &&  “ (CitySeeded mask s q cols source tail ) ”
  &&  (((seen + (source * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i seen source 0 (rows * cols ) s )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_flood_partial_solve_wit_4 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (vertex: Z) (source: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : ((Znth source mask 0) <> 0)) (PreH2 : (source < cols)) (PreH3 : (1 <= rows)) (PreH4 : (rows <= 500)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cells = (rows * cols ))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : (vertex = cells)) (PreH10 : (0 <= source)) (PreH11 : (source <= cols)) (PreH12 : (0 <= tail)) (PreH13 : (tail <= source)) (PreH14 : (CitySeeded mask s q cols source tail )),
  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (source) (1) (s)) )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((Znth source mask 0) <> 0) ”
  &&  “ (source < cols) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (vertex = cells) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (0 <= tail) ”
  &&  “ (tail <= source) ”
  &&  “ (CitySeeded mask s q cols source tail ) ”
  &&  (((queue + (tail * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i queue tail 0 (rows * cols ) q )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (source) (1) (s)) )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
.

Definition city_flood_partial_solve_wit_5 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (vertex: Z) (head: Z) (tail: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (head < tail)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex <= cells)) (PreH11 : (0 <= head)) (PreH12 : (head <= tail)) (PreH13 : (tail <= cells)) (PreH14 : (CityFloodProgress h mask s q rows cols head tail (-1) 0 )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (head < tail) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source = cols) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= cells) ”
  &&  “ (0 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= cells) ”
  &&  “ (CityFloodProgress h mask s q rows cols head tail (-1) 0 ) ”
  &&  (((queue + (head * sizeof(INT)))) # Int  |-> (Znth head q 0))
  **  (IntArray.missing_i queue head 0 (rows * cols ) q )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
.

Definition city_flood_partial_solve_wit_6 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (direction < 4)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (1 <= head)) (PreH10 : (head <= tail)) (PreH11 : (tail <= cells)) (PreH12 : (0 <= vertex)) (PreH13 : (vertex < cells)) (PreH14 : (0 <= direction)) (PreH15 : (direction <= 4)) (PreH16 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH17 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < (rows * cols )) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction < 4) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source = cols) ”
  &&  “ (1 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (q) (0))) ”
  &&  “ (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction ) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_flood_partial_solve_wit_7 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (1 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source = cols) ”
  &&  “ (1 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (q) (0))) ”
  &&  “ (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction ) ”
  &&  (((height + (retval * sizeof(INT)))) # Int  |-> (Znth retval h 0))
  **  (IntArray.missing_i height retval 0 (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_flood_partial_solve_wit_8 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH12 : (source = cols)) (PreH13 : (1 <= head)) (PreH14 : (head <= tail)) (PreH15 : (tail <= cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source = cols) ”
  &&  “ (1 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (q) (0))) ”
  &&  “ (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction ) ”
  &&  (((height + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex h 0))
  **  (IntArray.missing_i height vertex 0 (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_flood_partial_solve_wit_9 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH2 : (retval >= 0)) (PreH3 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH4 : ((-1) <= retval)) (PreH5 : (retval < (rows * cols ))) (PreH6 : (direction < 4)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH13 : (source = cols)) (PreH14 : (1 <= head)) (PreH15 : (head <= tail)) (PreH16 : (tail <= cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex < cells)) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ ((Znth retval h 0) < (Znth vertex h 0)) ”
  &&  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source = cols) ”
  &&  “ (1 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (tail <= cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (q) (0))) ”
  &&  “ (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction ) ”
  &&  (((seen + (retval * sizeof(INT)))) # Int  |-> (Znth retval s 0))
  **  (IntArray.missing_i seen retval 0 (rows * cols ) s )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_flood_partial_solve_wit_10 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (source = cols)) (PreH7 : (1 <= head)) (PreH8 : (head <= tail)) (PreH9 : (0 <= tail)) (PreH10 : (tail < cells)) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (0 <= direction)) (PreH14 : (direction < 4)) (PreH15 : (0 <= neighbor)) (PreH16 : (neighbor < cells)) (PreH17 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH18 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH19 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (source = cols) ”
  &&  “ (1 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (0 <= tail) ”
  &&  “ (tail < cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction < 4) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < cells) ”
  &&  “ (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0))) ”
  &&  “ (((@Znth Z) (neighbor) (s) (0)) = 0) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (q) (0))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction ) ”
  &&  (((seen + (neighbor * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i seen neighbor 0 (rows * cols ) s )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_flood_partial_solve_wit_11 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (s: (@list Z)) (q: (@list Z)) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (direction: Z) (neighbor: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (source = cols)) (PreH7 : (1 <= head)) (PreH8 : (head <= tail)) (PreH9 : (0 <= tail)) (PreH10 : (tail < cells)) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (0 <= direction)) (PreH14 : (direction < 4)) (PreH15 : (0 <= neighbor)) (PreH16 : (neighbor < cells)) (PreH17 : (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH18 : (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0)))) (PreH19 : (((@Znth Z) (neighbor) (s) (0)) = 0)) (PreH20 : (vertex = ((@Znth Z) ((head - 1 )) (q) (0)))) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction )),
  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (neighbor) (1) (s)) )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (source = cols) ”
  &&  “ (1 <= head) ”
  &&  “ (head <= tail) ”
  &&  “ (0 <= tail) ”
  &&  “ (tail < cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction < 4) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < cells) ”
  &&  “ (neighbor = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ (((@Znth Z) (neighbor) (h) (0)) < ((@Znth Z) (vertex) (h) (0))) ”
  &&  “ (((@Znth Z) (neighbor) (s) (0)) = 0) ”
  &&  “ (vertex = ((@Znth Z) ((head - 1 )) (q) (0))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (CityFloodProgress h mask s q rows cols (head - 1 ) tail vertex direction ) ”
  &&  (((queue + (tail * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i queue tail 0 (rows * cols ) q )
  **  (IntArray.full seen (rows * cols ) ((@replace_Znth Z) (neighbor) (1) (s)) )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
.

Definition city_flood_partial_solve_wit_12 :=
forall (h: (@list Z)) (mask: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (cells: Z) (source: Z) (head: Z) (tail: Z) (vertex: Z) (column: Z) (missing: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (column < cols)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : (source = cols)) (PreH9 : (head = tail)) (PreH10 : (0 <= tail)) (PreH11 : (tail <= cells)) (PreH12 : (0 <= vertex)) (PreH13 : (vertex <= cells)) (PreH14 : (0 <= column)) (PreH15 : (column <= cols)) (PreH16 : (0 <= missing)) (PreH17 : (missing <= column)) (PreH18 : (CityFloodResult h mask s rows cols column missing )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (column < cols) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (source = cols) ”
  &&  “ (head = tail) ”
  &&  “ (0 <= tail) ”
  &&  “ (tail <= cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= cells) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= cols) ”
  &&  “ (0 <= missing) ”
  &&  “ (missing <= column) ”
  &&  “ (CityFloodResult h mask s rows cols column missing ) ”
  &&  (((seen + (((cells - cols ) + column ) * sizeof(INT)))) # Int  |-> (Znth ((cells - cols ) + column ) s 0))
  **  (IntArray.missing_i seen ((cells - cols ) + column ) 0 (rows * cols ) s )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full queue (rows * cols ) q )
.

(*----- Function city_make_buckets -----*)

Definition city_make_buckets_safety_wit_1 :=
forall (h: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z)  (PreH1 : (1 <= cells)) (PreH2 : (cells <= 250000)) (PreH3 : (1 <= max_height)) (PreH4 : (max_height <= 1000000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "level" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous cells p0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_make_buckets_safety_wit_2 :=
forall (h: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (b: (@list Z))  (PreH1 : (level <= max_height)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (0 <= level)) (PreH8 : (level <= (max_height + 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p0 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition city_make_buckets_safety_wit_3 :=
forall (h: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (b: (@list Z))  (PreH1 : (level <= max_height)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (0 <= level)) (PreH8 : (level <= (max_height + 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_make_buckets_safety_wit_4 :=
forall (h: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (b: (@list Z))  (PreH1 : (level <= max_height)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (0 <= level)) (PreH8 : (level <= (max_height + 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  (IntArray.full bucket_head (max_height + 1 ) ((@replace_Znth Z) (level) ((-1)) (b)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full height cells h )
  **  (IntArray.full previous cells p0 )
|--
  “ ((level + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition city_make_buckets_safety_wit_5 :=
forall (h: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (b: (@list Z))  (PreH1 : (level <= max_height)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (0 <= level)) (PreH8 : (level <= (max_height + 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  (IntArray.full bucket_head (max_height + 1 ) ((@replace_Znth Z) (level) ((-1)) (b)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full height cells h )
  **  (IntArray.full previous cells p0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_make_buckets_safety_wit_6 :=
forall (h: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (b: (@list Z))  (PreH1 : (level > max_height)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (0 <= level)) (PreH8 : (level <= (max_height + 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  ((( &( "vertex" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_make_buckets_safety_wit_7 :=
forall (h: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (b: (@list Z)) (p: (@list Z)) (level: Z) (vertex: Z) (value: Z)  (PreH1 : (1 <= cells)) (PreH2 : (cells <= 250000)) (PreH3 : (1 <= max_height)) (PreH4 : (max_height <= 1000000)) (PreH5 : (level = (max_height + 1 ))) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < cells)) (PreH8 : (value = ((@Znth Z) (vertex) (h) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= max_height)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH12 : (CityBuckets h b p cells max_height vertex )),
  (IntArray.full bucket_head (max_height + 1 ) ((@replace_Znth Z) (value) (vertex) (b)) )
  **  (IntArray.full previous cells ((@replace_Znth Z) (vertex) ((Znth value b 0)) (p)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full height cells h )
|--
  “ ((vertex + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (vertex + 1 )) ”
.

Definition city_make_buckets_safety_wit_8 :=
forall (h: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (b: (@list Z)) (p: (@list Z)) (level: Z) (vertex: Z) (value: Z)  (PreH1 : (1 <= cells)) (PreH2 : (cells <= 250000)) (PreH3 : (1 <= max_height)) (PreH4 : (max_height <= 1000000)) (PreH5 : (level = (max_height + 1 ))) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < cells)) (PreH8 : (value = ((@Znth Z) (vertex) (h) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= max_height)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH12 : (CityBuckets h b p cells max_height vertex )),
  (IntArray.full bucket_head (max_height + 1 ) ((@replace_Znth Z) (value) (vertex) (b)) )
  **  (IntArray.full previous cells ((@replace_Znth Z) (vertex) ((Znth value b 0)) (p)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full height cells h )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_make_buckets_entail_wit_1 :=
(
forall (h: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z)  (PreH1 : (1 <= cells)) (PreH2 : (cells <= 250000)) (PreH3 : (1 <= max_height)) (PreH4 : (max_height <= 1000000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous cells p0 )
|--
  EX (level: Z)  (b: (@list Z)) ,
  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level) ”
  &&  “ (level <= (max_height + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1))) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p0 )
) \/
(
forall (h: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (cells: Z) (max_height: Z)  (PreH1 : (((@Zlength Z) (p0)) = cells)) (PreH2 : (((@Zlength Z) (b0)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (h)) = cells)) (PreH4 : (1 <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : (1 <= max_height)) (PreH7 : (max_height <= 1000000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (b0) (0)) = (-1))) ”
  &&  emp
).

Definition city_make_buckets_entail_wit_1_split_goal_1 :=
forall (h: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (cells: Z) (max_height: Z)  (PreH1 : (((@Zlength Z) (p0)) = cells)) (PreH2 : (((@Zlength Z) (b0)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (h)) = cells)) (PreH4 : (1 <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : (1 <= max_height)) (PreH7 : (max_height <= 1000000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  forall (i : Z), (((0 <= i) /\ (i < 0)) -> (((@Znth Z) (i) (b0) (0)) = (-1)))
.

Definition city_make_buckets_entail_wit_2 :=
(
forall (h: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (b: (@list Z))  (PreH1 : (level <= max_height)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (0 <= level)) (PreH8 : (level <= (max_height + 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  (IntArray.full bucket_head (max_height + 1 ) ((@replace_Znth Z) (level) ((-1)) (b)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  (IntArray.full height cells h )
  **  (IntArray.full previous cells p0 )
|--
  EX (level_2: Z)  (b_2: (@list Z)) ,
  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level_2) ”
  &&  “ (level_2 <= (max_height + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < level_2)) -> (((@Znth Z) (i) (b_2) (0)) = (-1))) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level_2)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous cells p0 )
) \/
(
forall (h: (@list Z)) (p0: (@list Z)) (cells: Z) (max_height: Z) (level: Z) (b: (@list Z))  (PreH1 : (((@Zlength Z) (p0)) = cells)) (PreH2 : (((@Zlength Z) (h)) = cells)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (level) ((-1)) (b)))) = (max_height + 1 ))) (PreH4 : (level <= max_height)) (PreH5 : (1 <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= (max_height + 1 ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < (level + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (level) ((-1)) (b))) (0)) = (-1))) ”
  &&  emp
).

Definition city_make_buckets_entail_wit_2_split_goal_1 :=
forall (h: (@list Z)) (p0: (@list Z)) (cells: Z) (max_height: Z) (level: Z) (b: (@list Z))  (PreH1 : (((@Zlength Z) (p0)) = cells)) (PreH2 : (((@Zlength Z) (h)) = cells)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (level) ((-1)) (b)))) = (max_height + 1 ))) (PreH4 : (level <= max_height)) (PreH5 : (1 <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= (max_height + 1 ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  forall (i : Z), (((0 <= i) /\ (i < (level + 1 ))) -> (((@Znth Z) (i) (((@replace_Znth Z) (level) ((-1)) (b))) (0)) = (-1)))
.

Definition city_make_buckets_entail_wit_3 :=
(
forall (h: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (b: (@list Z))  (PreH1 : (level > max_height)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (0 <= level)) (PreH8 : (level <= (max_height + 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  ((( &( "vertex" ) )) # Int  |-> 0)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p0 )
|--
  EX (level_2: Z)  (vertex: Z)  (b_2: (@list Z))  (p: (@list Z)) ,
  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (level_2 = (max_height + 1 )) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= cells) ”
  &&  “ (CityBuckets h b_2 p cells max_height vertex ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous cells p )
) \/
(
forall (h: (@list Z)) (p0: (@list Z)) (cells: Z) (max_height: Z) (level: Z) (b: (@list Z))  (PreH1 : (((@Zlength Z) (p0)) = cells)) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (h)) = cells)) (PreH4 : (level > max_height)) (PreH5 : (1 <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= (max_height + 1 ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  TT && emp 
|--
  “ (CityBuckets h b p0 cells max_height 0 ) ”
  &&  emp
).

Definition city_make_buckets_entail_wit_3_split_goal_1 :=
forall (h: (@list Z)) (p0: (@list Z)) (cells: Z) (max_height: Z) (level: Z) (b: (@list Z))  (PreH1 : (((@Zlength Z) (p0)) = cells)) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (h)) = cells)) (PreH4 : (level > max_height)) (PreH5 : (1 <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= (max_height + 1 ))) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  (CityBuckets h b p0 cells max_height 0 )
.

Definition city_make_buckets_entail_wit_4 :=
(
forall (h: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (vertex: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex < cells)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (level = (max_height + 1 ))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : (CityBuckets h b p cells max_height vertex )),
  (IntArray.full height cells h )
  **  ((( &( "value" ) )) # Int  |-> (Znth vertex h 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p )
|--
  EX (b_2: (@list Z))  (p_2: (@list Z))  (level_2: Z)  (vertex_2: Z)  (value: Z) ,
  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ (level_2 = (max_height + 1 )) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 < cells) ”
  &&  “ (value = ((@Znth Z) (vertex_2) (h) (0))) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= max_height) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (CityBuckets h b_2 p_2 cells max_height vertex_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous cells p_2 )
) \/
(
forall (h: (@list Z)) (cells: Z) (max_height: Z) (level: Z) (vertex: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = cells)) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (h)) = cells)) (PreH4 : (vertex < cells)) (PreH5 : (1 <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (level = (max_height + 1 ))) (PreH11 : (0 <= vertex)) (PreH12 : (vertex <= cells)) (PreH13 : (CityBuckets h b p cells max_height vertex )),
  TT && emp 
|--
  “ (((@Znth Z) (vertex) (h) (0)) <= max_height) ”
  &&  “ (1 <= ((@Znth Z) (vertex) (h) (0))) ”
  &&  emp
).

Definition city_make_buckets_entail_wit_4_split_goal_1 :=
forall (h: (@list Z)) (cells: Z) (max_height: Z) (level: Z) (vertex: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = cells)) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (h)) = cells)) (PreH4 : (vertex < cells)) (PreH5 : (1 <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (level = (max_height + 1 ))) (PreH11 : (0 <= vertex)) (PreH12 : (vertex <= cells)) (PreH13 : (CityBuckets h b p cells max_height vertex )),
  (((@Znth Z) (vertex) (h) (0)) <= max_height)
.

Definition city_make_buckets_entail_wit_4_split_goal_2 :=
forall (h: (@list Z)) (cells: Z) (max_height: Z) (level: Z) (vertex: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = cells)) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (h)) = cells)) (PreH4 : (vertex < cells)) (PreH5 : (1 <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (level = (max_height + 1 ))) (PreH11 : (0 <= vertex)) (PreH12 : (vertex <= cells)) (PreH13 : (CityBuckets h b p cells max_height vertex )),
  (1 <= ((@Znth Z) (vertex) (h) (0)))
.

Definition city_make_buckets_entail_wit_5 :=
(
forall (h: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (b: (@list Z)) (p: (@list Z)) (level: Z) (vertex: Z) (value: Z)  (PreH1 : (1 <= cells)) (PreH2 : (cells <= 250000)) (PreH3 : (1 <= max_height)) (PreH4 : (max_height <= 1000000)) (PreH5 : (level = (max_height + 1 ))) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < cells)) (PreH8 : (value = ((@Znth Z) (vertex) (h) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= max_height)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH12 : (CityBuckets h b p cells max_height vertex )),
  (IntArray.full bucket_head (max_height + 1 ) ((@replace_Znth Z) (value) (vertex) (b)) )
  **  (IntArray.full previous cells ((@replace_Znth Z) (vertex) ((Znth value b 0)) (p)) )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> (vertex + 1 ))
  **  (IntArray.full height cells h )
|--
  EX (level_2: Z)  (vertex_2: Z)  (b_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (level_2 = (max_height + 1 )) ”
  &&  “ (0 <= vertex_2) ”
  &&  “ (vertex_2 <= cells) ”
  &&  “ (CityBuckets h b_2 p_2 cells max_height vertex_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "level" ) )) # Int  |-> level_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous cells p_2 )
) \/
(
forall (h: (@list Z)) (cells: Z) (max_height: Z) (b: (@list Z)) (p: (@list Z)) (level: Z) (vertex: Z) (value: Z)  (PreH1 : (((@Zlength Z) (h)) = cells)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (vertex) ((Znth value b 0)) (p)))) = cells)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (value) (vertex) (b)))) = (max_height + 1 ))) (PreH4 : (1 <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : (1 <= max_height)) (PreH7 : (max_height <= 1000000)) (PreH8 : (level = (max_height + 1 ))) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < cells)) (PreH11 : (value = ((@Znth Z) (vertex) (h) (0)))) (PreH12 : (1 <= value)) (PreH13 : (value <= max_height)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH15 : (CityBuckets h b p cells max_height vertex )),
  TT && emp 
|--
  “ (CityBuckets h ((@replace_Znth Z) (value) (vertex) (b)) ((@replace_Znth Z) (vertex) ((Znth value b 0)) (p)) cells max_height (vertex + 1 ) ) ”
  &&  emp
).

Definition city_make_buckets_entail_wit_5_split_goal_1 :=
forall (h: (@list Z)) (cells: Z) (max_height: Z) (b: (@list Z)) (p: (@list Z)) (level: Z) (vertex: Z) (value: Z)  (PreH1 : (((@Zlength Z) (h)) = cells)) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (vertex) ((Znth value b 0)) (p)))) = cells)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (value) (vertex) (b)))) = (max_height + 1 ))) (PreH4 : (1 <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : (1 <= max_height)) (PreH7 : (max_height <= 1000000)) (PreH8 : (level = (max_height + 1 ))) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < cells)) (PreH11 : (value = ((@Znth Z) (vertex) (h) (0)))) (PreH12 : (1 <= value)) (PreH13 : (value <= max_height)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH15 : (CityBuckets h b p cells max_height vertex )),
  (CityBuckets h ((@replace_Znth Z) (value) (vertex) (b)) ((@replace_Znth Z) (vertex) ((Znth value b 0)) (p)) cells max_height (vertex + 1 ) )
.

Definition city_make_buckets_return_wit_1 :=
(
forall (h: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (vertex: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex >= cells)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (level = (max_height + 1 ))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : (CityBuckets h b p cells max_height vertex )),
  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p )
|--
  EX (b_2: (@list Z))  (p_2: (@list Z)) ,
  “ (CityBuckets h b_2 p_2 cells max_height cells ) ”
  &&  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous cells p_2 )
) \/
(
forall (h: (@list Z)) (cells: Z) (max_height: Z) (level: Z) (vertex: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex >= cells)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (level = (max_height + 1 ))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : (CityBuckets h b p cells max_height vertex )),
  TT && emp 
|--
  “ (CityBuckets h b p cells max_height cells ) ”
  &&  emp
).

Definition city_make_buckets_return_wit_1_split_goal_1 :=
forall (h: (@list Z)) (cells: Z) (max_height: Z) (level: Z) (vertex: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex >= cells)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (level = (max_height + 1 ))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : (CityBuckets h b p cells max_height vertex )),
  (CityBuckets h b p cells max_height cells )
.

Definition city_make_buckets_partial_solve_wit_1 :=
forall (h: (@list Z)) (p0: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (b: (@list Z))  (PreH1 : (level <= max_height)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (0 <= level)) (PreH8 : (level <= (max_height + 1 ))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1)))),
  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p0 )
|--
  “ (level <= max_height) ”
  &&  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level) ”
  &&  “ (level <= (max_height + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < level)) -> (((@Znth Z) (i) (b) (0)) = (-1))) ”
  &&  (((bucket_head + (level * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i bucket_head level 0 (max_height + 1 ) b )
  **  (IntArray.full height cells h )
  **  (IntArray.full previous cells p0 )
.

Definition city_make_buckets_partial_solve_wit_2 :=
forall (h: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (level: Z) (vertex: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex < cells)) (PreH2 : (1 <= cells)) (PreH3 : (cells <= 250000)) (PreH4 : (1 <= max_height)) (PreH5 : (max_height <= 1000000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH7 : (level = (max_height + 1 ))) (PreH8 : (0 <= vertex)) (PreH9 : (vertex <= cells)) (PreH10 : (CityBuckets h b p cells max_height vertex )),
  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p )
|--
  “ (vertex < cells) ”
  &&  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (level = (max_height + 1 )) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= cells) ”
  &&  “ (CityBuckets h b p cells max_height vertex ) ”
  &&  (((height + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex h 0))
  **  (IntArray.missing_i height vertex 0 cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p )
.

Definition city_make_buckets_partial_solve_wit_3 :=
forall (h: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (b: (@list Z)) (p: (@list Z)) (level: Z) (vertex: Z) (value: Z)  (PreH1 : (1 <= cells)) (PreH2 : (cells <= 250000)) (PreH3 : (1 <= max_height)) (PreH4 : (max_height <= 1000000)) (PreH5 : (level = (max_height + 1 ))) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < cells)) (PreH8 : (value = ((@Znth Z) (vertex) (h) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= max_height)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH12 : (CityBuckets h b p cells max_height vertex )),
  (IntArray.full height cells h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous cells p )
|--
  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ (level = (max_height + 1 )) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (value = ((@Znth Z) (vertex) (h) (0))) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= max_height) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (CityBuckets h b p cells max_height vertex ) ”
  &&  (((bucket_head + (value * sizeof(INT)))) # Int  |-> (Znth value b 0))
  **  (IntArray.missing_i bucket_head value 0 (max_height + 1 ) b )
  **  (IntArray.full height cells h )
  **  (IntArray.full previous cells p )
.

Definition city_make_buckets_partial_solve_wit_4 :=
forall (h: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (b: (@list Z)) (p: (@list Z)) (level: Z) (vertex: Z) (value: Z)  (PreH1 : (1 <= cells)) (PreH2 : (cells <= 250000)) (PreH3 : (1 <= max_height)) (PreH4 : (max_height <= 1000000)) (PreH5 : (level = (max_height + 1 ))) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < cells)) (PreH8 : (value = ((@Znth Z) (vertex) (h) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= max_height)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH12 : (CityBuckets h b p cells max_height vertex )),
  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full height cells h )
  **  (IntArray.full previous cells p )
|--
  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ (level = (max_height + 1 )) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (value = ((@Znth Z) (vertex) (h) (0))) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= max_height) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (CityBuckets h b p cells max_height vertex ) ”
  &&  (((previous + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i previous vertex 0 cells p )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full height cells h )
.

Definition city_make_buckets_partial_solve_wit_5 :=
forall (h: (@list Z)) (height: Z) (cells: Z) (max_height: Z) (bucket_head: Z) (previous: Z) (b: (@list Z)) (p: (@list Z)) (level: Z) (vertex: Z) (value: Z)  (PreH1 : (1 <= cells)) (PreH2 : (cells <= 250000)) (PreH3 : (1 <= max_height)) (PreH4 : (max_height <= 1000000)) (PreH5 : (level = (max_height + 1 ))) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < cells)) (PreH8 : (value = ((@Znth Z) (vertex) (h) (0)))) (PreH9 : (1 <= value)) (PreH10 : (value <= max_height)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH12 : (CityBuckets h b p cells max_height vertex )),
  (IntArray.full previous cells ((@replace_Znth Z) (vertex) ((Znth value b 0)) (p)) )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full height cells h )
|--
  “ (1 <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ (level = (max_height + 1 )) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (value = ((@Znth Z) (vertex) (h) (0))) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= max_height) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cells)) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (CityBuckets h b p cells max_height vertex ) ”
  &&  (((bucket_head + (value * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i bucket_head value 0 (max_height + 1 ) b )
  **  (IntArray.full previous cells ((@replace_Znth Z) (vertex) ((Znth value b 0)) (p)) )
  **  (IntArray.full height cells h )
.

(*----- Function city_cell_bounds -----*)

Definition city_cell_bounds_safety_wit_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < (rows * cols ))) (PreH7 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "cells" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition city_cell_bounds_safety_wit_2 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < (rows * cols ))) (PreH7 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "high" ) )) # Int  |->_)
  **  ((( &( "low" ) )) # Int  |-> cols)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_cell_bounds_safety_wit_3 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < (rows * cols ))) (PreH7 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "high" ) )) # Int  |-> 0)
  **  ((( &( "low" ) )) # Int  |-> cols)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (((rows * cols ) - cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((rows * cols ) - cols )) ”
.

Definition city_cell_bounds_safety_wit_4 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex >= ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "high" ) )) # Int  |-> 0)
  **  ((( &( "low" ) )) # Int  |-> cols)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ ((vertex <> (INT_MIN)) \/ (cols <> (-1))) ”
  &&  “ (cols <> 0) ”
.

Definition city_cell_bounds_safety_wit_5 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex >= ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "high" ) )) # Int  |-> 0)
  **  ((( &( "low" ) )) # Int  |-> (vertex % ( cols ) ))
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (((vertex % ( cols ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((vertex % ( cols ) ) + 1 )) ”
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex >= ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "high" ) )) # Int  |-> 0)
  **  ((( &( "low" ) )) # Int  |-> (vertex % ( cols ) ))
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (((vertex % ( cols ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((vertex % ( cols ) ) + 1 )) ”
).

Definition city_cell_bounds_safety_wit_5_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex >= ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "high" ) )) # Int  |-> 0)
  **  ((( &( "low" ) )) # Int  |-> (vertex % ( cols ) ))
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (((vertex % ( cols ) ) + 1 ) <= INT_MAX) ”
.

Definition city_cell_bounds_safety_wit_5_split_goal_2 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex >= ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "high" ) )) # Int  |-> 0)
  **  ((( &( "low" ) )) # Int  |-> (vertex % ( cols ) ))
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ ((INT_MIN) <= ((vertex % ( cols ) ) + 1 )) ”
.

Definition city_cell_bounds_safety_wit_6 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex >= ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "high" ) )) # Int  |-> 0)
  **  ((( &( "low" ) )) # Int  |-> (vertex % ( cols ) ))
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_cell_bounds_safety_wit_7 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex >= ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "direction" ) )) # Int  |->_)
  **  ((( &( "high" ) )) # Int  |-> ((vertex % ( cols ) ) + 1 ))
  **  ((( &( "low" ) )) # Int  |-> (vertex % ( cols ) ))
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_cell_bounds_safety_wit_8 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex < ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "direction" ) )) # Int  |->_)
  **  ((( &( "high" ) )) # Int  |-> 0)
  **  ((( &( "low" ) )) # Int  |-> cols)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_cell_bounds_safety_wit_9 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (((@Zlength Z) (l0)) = cells)) (PreH7 : (((@Zlength Z) (r0)) = cells)) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < cells)) (PreH10 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH11 : (0 <= direction)) (PreH12 : (direction <= 4)) (PreH13 : (CityBoundsPartial h rows cols vertex direction low high )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition city_cell_bounds_safety_wit_10 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH2 : ((-1) <= retval)) (PreH3 : (retval < (rows * cols ))) (PreH4 : (direction < 4)) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cells = (rows * cols ))) (PreH10 : (((@Zlength Z) (l0)) = cells)) (PreH11 : (((@Zlength Z) (r0)) = cells)) (PreH12 : (0 <= vertex)) (PreH13 : (vertex < cells)) (PreH14 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH15 : (0 <= direction)) (PreH16 : (direction <= 4)) (PreH17 : (CityBoundsPartial h rows cols vertex direction low high )),
  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_cell_bounds_safety_wit_11 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) > high)) (PreH2 : ((Znth retval l0 0) < low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> (Znth retval r0 0))
  **  ((( &( "low" ) )) # Int  |-> (Znth retval l0 0))
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_cell_bounds_safety_wit_12 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) > high)) (PreH2 : ((Znth retval l0 0) < low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> (Znth retval r0 0))
  **  ((( &( "low" ) )) # Int  |-> (Znth retval l0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_cell_bounds_safety_wit_13 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) > high)) (PreH2 : ((Znth retval l0 0) >= low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> (Znth retval r0 0))
  **  ((( &( "low" ) )) # Int  |-> low)
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_cell_bounds_safety_wit_14 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) > high)) (PreH2 : ((Znth retval l0 0) >= low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> (Znth retval r0 0))
  **  ((( &( "low" ) )) # Int  |-> low)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_cell_bounds_safety_wit_15 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) <= high)) (PreH2 : ((Znth retval l0 0) < low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> (Znth retval l0 0))
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_cell_bounds_safety_wit_16 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) <= high)) (PreH2 : ((Znth retval l0 0) < low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> (Znth retval l0 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_cell_bounds_safety_wit_17 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) <= high)) (PreH2 : ((Znth retval l0 0) >= low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_cell_bounds_safety_wit_18 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) <= high)) (PreH2 : ((Znth retval l0 0) >= low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_cell_bounds_safety_wit_19 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH2 : (retval >= 0)) (PreH3 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH4 : ((-1) <= retval)) (PreH5 : (retval < (rows * cols ))) (PreH6 : (direction < 4)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (((@Zlength Z) (l0)) = cells)) (PreH13 : (((@Zlength Z) (r0)) = cells)) (PreH14 : (0 <= vertex)) (PreH15 : (vertex < cells)) (PreH16 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH17 : (0 <= direction)) (PreH18 : (direction <= 4)) (PreH19 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_cell_bounds_safety_wit_20 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH2 : (retval >= 0)) (PreH3 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH4 : ((-1) <= retval)) (PreH5 : (retval < (rows * cols ))) (PreH6 : (direction < 4)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (((@Zlength Z) (l0)) = cells)) (PreH13 : (((@Zlength Z) (r0)) = cells)) (PreH14 : (0 <= vertex)) (PreH15 : (vertex < cells)) (PreH16 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH17 : (0 <= direction)) (PreH18 : (direction <= 4)) (PreH19 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full height (rows * cols ) h )
  **  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_cell_bounds_safety_wit_21 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : (((@Zlength Z) (l0)) = cells)) (PreH12 : (((@Zlength Z) (r0)) = cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex < cells)) (PreH15 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH16 : (0 <= direction)) (PreH17 : (direction <= 4)) (PreH18 : (CityBoundsPartial h rows cols vertex direction low high )),
  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ ((direction + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (direction + 1 )) ”
.

Definition city_cell_bounds_safety_wit_22 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : (((@Zlength Z) (l0)) = cells)) (PreH12 : (((@Zlength Z) (r0)) = cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex < cells)) (PreH15 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH16 : (0 <= direction)) (PreH17 : (direction <= 4)) (PreH18 : (CityBoundsPartial h rows cols vertex direction low high )),
  ((( &( "neighbor" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_cell_bounds_entail_wit_1_1 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex >= ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "direction" ) )) # Int  |-> 0)
  **  ((( &( "high" ) )) # Int  |-> ((vertex % ( cols ) ) + 1 ))
  **  ((( &( "low" ) )) # Int  |-> (vertex % ( cols ) ))
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  EX (cells: Z)  (direction: Z)  (high: Z)  (low: Z) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z)  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (vertex >= ((rows * cols ) - cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  TT && emp 
|--
  “ (CityBoundsPartial h rows cols vertex 0 (vertex % ( cols ) ) ((vertex % ( cols ) ) + 1 ) ) ”
  &&  emp
).

Definition city_cell_bounds_entail_wit_1_1_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z)  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (vertex >= ((rows * cols ) - cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  (CityBoundsPartial h rows cols vertex 0 (vertex % ( cols ) ) ((vertex % ( cols ) ) + 1 ) )
.

Definition city_cell_bounds_entail_wit_1_2 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z)  (PreH1 : (vertex < ((rows * cols ) - cols ))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < (rows * cols ))) (PreH8 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  ((( &( "direction" ) )) # Int  |-> 0)
  **  ((( &( "high" ) )) # Int  |-> 0)
  **  ((( &( "low" ) )) # Int  |-> cols)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  EX (cells: Z)  (direction: Z)  (high: Z)  (low: Z) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> direction)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z)  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (vertex < ((rows * cols ) - cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  TT && emp 
|--
  “ (CityBoundsPartial h rows cols vertex 0 cols 0 ) ”
  &&  emp
).

Definition city_cell_bounds_entail_wit_1_2_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z)  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (vertex < ((rows * cols ) - cols ))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < (rows * cols ))) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )),
  (CityBoundsPartial h rows cols vertex 0 cols 0 )
.

Definition city_cell_bounds_entail_wit_2_1 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) > high)) (PreH2 : ((Znth retval l0 0) < low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  ((( &( "high" ) )) # Int  |-> (Znth retval r0 0))
  **  ((( &( "low" ) )) # Int  |-> (Znth retval l0 0))
|--
  EX (cells_2: Z)  (direction_2: Z)  (high_2: Z)  (low_2: Z) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells_2) ”
  &&  “ (((@Zlength Z) (r0)) = cells_2) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells_2) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction_2 low_2 high_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  ((( &( "high" ) )) # Int  |-> high_2)
  **  ((( &( "low" ) )) # Int  |-> low_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : ((Znth retval r0 0) > high)) (PreH5 : ((Znth retval l0 0) < low)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : (((@Zlength Z) (l0)) = cells)) (PreH18 : (((@Zlength Z) (r0)) = cells)) (PreH19 : (0 <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (CityBoundsPartial h rows cols vertex direction low high )),
  TT && emp 
|--
  “ (CityBoundsPartial h rows cols vertex (direction + 1 ) (Znth retval l0 0) (Znth retval r0 0) ) ”
  &&  emp
).

Definition city_cell_bounds_entail_wit_2_1_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : ((Znth retval r0 0) > high)) (PreH5 : ((Znth retval l0 0) < low)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : (((@Zlength Z) (l0)) = cells)) (PreH18 : (((@Zlength Z) (r0)) = cells)) (PreH19 : (0 <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (CityBoundsPartial h rows cols vertex direction low high )),
  (CityBoundsPartial h rows cols vertex (direction + 1 ) (Znth retval l0 0) (Znth retval r0 0) )
.

Definition city_cell_bounds_entail_wit_2_2 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) > high)) (PreH2 : ((Znth retval l0 0) >= low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  ((( &( "high" ) )) # Int  |-> (Znth retval r0 0))
  **  ((( &( "low" ) )) # Int  |-> low)
|--
  EX (cells_2: Z)  (direction_2: Z)  (high_2: Z)  (low_2: Z) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells_2) ”
  &&  “ (((@Zlength Z) (r0)) = cells_2) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells_2) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction_2 low_2 high_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  ((( &( "high" ) )) # Int  |-> high_2)
  **  ((( &( "low" ) )) # Int  |-> low_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : ((Znth retval r0 0) > high)) (PreH5 : ((Znth retval l0 0) >= low)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : (((@Zlength Z) (l0)) = cells)) (PreH18 : (((@Zlength Z) (r0)) = cells)) (PreH19 : (0 <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (CityBoundsPartial h rows cols vertex direction low high )),
  TT && emp 
|--
  “ (CityBoundsPartial h rows cols vertex (direction + 1 ) low (Znth retval r0 0) ) ”
  &&  emp
).

Definition city_cell_bounds_entail_wit_2_2_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : ((Znth retval r0 0) > high)) (PreH5 : ((Znth retval l0 0) >= low)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : (((@Zlength Z) (l0)) = cells)) (PreH18 : (((@Zlength Z) (r0)) = cells)) (PreH19 : (0 <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (CityBoundsPartial h rows cols vertex direction low high )),
  (CityBoundsPartial h rows cols vertex (direction + 1 ) low (Znth retval r0 0) )
.

Definition city_cell_bounds_entail_wit_2_3 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) <= high)) (PreH2 : ((Znth retval l0 0) < low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> (Znth retval l0 0))
|--
  EX (cells_2: Z)  (direction_2: Z)  (high_2: Z)  (low_2: Z) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells_2) ”
  &&  “ (((@Zlength Z) (r0)) = cells_2) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells_2) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction_2 low_2 high_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  ((( &( "high" ) )) # Int  |-> high_2)
  **  ((( &( "low" ) )) # Int  |-> low_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : ((Znth retval r0 0) <= high)) (PreH5 : ((Znth retval l0 0) < low)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : (((@Zlength Z) (l0)) = cells)) (PreH18 : (((@Zlength Z) (r0)) = cells)) (PreH19 : (0 <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (CityBoundsPartial h rows cols vertex direction low high )),
  TT && emp 
|--
  “ (CityBoundsPartial h rows cols vertex (direction + 1 ) (Znth retval l0 0) high ) ”
  &&  emp
).

Definition city_cell_bounds_entail_wit_2_3_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : ((Znth retval r0 0) <= high)) (PreH5 : ((Znth retval l0 0) < low)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : (((@Zlength Z) (l0)) = cells)) (PreH18 : (((@Zlength Z) (r0)) = cells)) (PreH19 : (0 <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (CityBoundsPartial h rows cols vertex direction low high )),
  (CityBoundsPartial h rows cols vertex (direction + 1 ) (Znth retval l0 0) high )
.

Definition city_cell_bounds_entail_wit_2_4 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) <= high)) (PreH2 : ((Znth retval l0 0) >= low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
|--
  EX (cells_2: Z)  (direction_2: Z)  (high_2: Z)  (low_2: Z) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells_2) ”
  &&  “ (((@Zlength Z) (r0)) = cells_2) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells_2) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction_2 low_2 high_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  ((( &( "high" ) )) # Int  |-> high_2)
  **  ((( &( "low" ) )) # Int  |-> low_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : ((Znth retval r0 0) <= high)) (PreH5 : ((Znth retval l0 0) >= low)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : (((@Zlength Z) (l0)) = cells)) (PreH18 : (((@Zlength Z) (r0)) = cells)) (PreH19 : (0 <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (CityBoundsPartial h rows cols vertex direction low high )),
  TT && emp 
|--
  “ (CityBoundsPartial h rows cols vertex (direction + 1 ) low high ) ”
  &&  emp
).

Definition city_cell_bounds_entail_wit_2_4_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : ((Znth retval r0 0) <= high)) (PreH5 : ((Znth retval l0 0) >= low)) (PreH6 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH7 : (retval >= 0)) (PreH8 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH9 : ((-1) <= retval)) (PreH10 : (retval < (rows * cols ))) (PreH11 : (direction < 4)) (PreH12 : (1 <= rows)) (PreH13 : (rows <= 500)) (PreH14 : (1 <= cols)) (PreH15 : (cols <= 500)) (PreH16 : (cells = (rows * cols ))) (PreH17 : (((@Zlength Z) (l0)) = cells)) (PreH18 : (((@Zlength Z) (r0)) = cells)) (PreH19 : (0 <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH22 : (0 <= direction)) (PreH23 : (direction <= 4)) (PreH24 : (CityBoundsPartial h rows cols vertex direction low high )),
  (CityBoundsPartial h rows cols vertex (direction + 1 ) low high )
.

Definition city_cell_bounds_entail_wit_2_5 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH2 : (retval >= 0)) (PreH3 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH4 : ((-1) <= retval)) (PreH5 : (retval < (rows * cols ))) (PreH6 : (direction < 4)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (((@Zlength Z) (l0)) = cells)) (PreH13 : (((@Zlength Z) (r0)) = cells)) (PreH14 : (0 <= vertex)) (PreH15 : (vertex < cells)) (PreH16 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH17 : (0 <= direction)) (PreH18 : (direction <= 4)) (PreH19 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full height (rows * cols ) h )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  EX (cells_2: Z)  (direction_2: Z)  (high_2: Z)  (low_2: Z) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells_2) ”
  &&  “ (((@Zlength Z) (r0)) = cells_2) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells_2) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction_2 low_2 high_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  ((( &( "high" ) )) # Int  |-> high_2)
  **  ((( &( "low" ) )) # Int  |-> low_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH5 : (retval >= 0)) (PreH6 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH7 : ((-1) <= retval)) (PreH8 : (retval < (rows * cols ))) (PreH9 : (direction < 4)) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : (cells = (rows * cols ))) (PreH15 : (((@Zlength Z) (l0)) = cells)) (PreH16 : (((@Zlength Z) (r0)) = cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex < cells)) (PreH19 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH20 : (0 <= direction)) (PreH21 : (direction <= 4)) (PreH22 : (CityBoundsPartial h rows cols vertex direction low high )),
  TT && emp 
|--
  “ (CityBoundsPartial h rows cols vertex (direction + 1 ) low high ) ”
  &&  emp
).

Definition city_cell_bounds_entail_wit_2_5_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : ((Znth retval h 0) >= (Znth vertex h 0))) (PreH5 : (retval >= 0)) (PreH6 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH7 : ((-1) <= retval)) (PreH8 : (retval < (rows * cols ))) (PreH9 : (direction < 4)) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : (cells = (rows * cols ))) (PreH15 : (((@Zlength Z) (l0)) = cells)) (PreH16 : (((@Zlength Z) (r0)) = cells)) (PreH17 : (0 <= vertex)) (PreH18 : (vertex < cells)) (PreH19 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH20 : (0 <= direction)) (PreH21 : (direction <= 4)) (PreH22 : (CityBoundsPartial h rows cols vertex direction low high )),
  (CityBoundsPartial h rows cols vertex (direction + 1 ) low high )
.

Definition city_cell_bounds_entail_wit_2_6 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : (((@Zlength Z) (l0)) = cells)) (PreH12 : (((@Zlength Z) (r0)) = cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex < cells)) (PreH15 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH16 : (0 <= direction)) (PreH17 : (direction <= 4)) (PreH18 : (CityBoundsPartial h rows cols vertex direction low high )),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "direction" ) )) # Int  |-> (direction + 1 ))
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  EX (cells_2: Z)  (direction_2: Z)  (high_2: Z)  (low_2: Z) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells_2) ”
  &&  “ (((@Zlength Z) (r0)) = cells_2) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells_2) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction_2) ”
  &&  “ (direction_2 <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction_2 low_2 high_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "direction" ) )) # Int  |-> direction_2)
  **  ((( &( "high" ) )) # Int  |-> high_2)
  **  ((( &( "low" ) )) # Int  |-> low_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (retval < 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  TT && emp 
|--
  “ (CityBoundsPartial h rows cols vertex (direction + 1 ) low high ) ”
  &&  emp
).

Definition city_cell_bounds_entail_wit_2_6_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH4 : (retval < 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (CityBoundsPartial h rows cols vertex (direction + 1 ) low high )
.

Definition city_cell_bounds_return_wit_1 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z)  (PreH1 : (direction >= 4)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (((@Zlength Z) (l0)) = cells)) (PreH8 : (((@Zlength Z) (r0)) = cells)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < cells)) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH12 : (0 <= direction)) (PreH13 : (direction <= 4)) (PreH14 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) ((@replace_Znth Z) (vertex) (high) (r0)) )
  **  (IntArray.full left (rows * cols ) ((@replace_Znth Z) (vertex) (low) (l0)) )
  **  (IntArray.full height (rows * cols ) h )
|--
  EX (l: (@list Z))  (r: (@list Z)) ,
  “ (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l) (0)) ((@Znth Z) (vertex) (r) (0)) ) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l) (0)) = ((@Znth Z) (i) (l0) (0))) /\ (((@Znth Z) (i) (r) (0)) = ((@Znth Z) (i) (r0) (0))))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z)  (PreH1 : (direction >= 4)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (((@Zlength Z) (l0)) = cells)) (PreH8 : (((@Zlength Z) (r0)) = cells)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < cells)) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH12 : (0 <= direction)) (PreH13 : (direction <= 4)) (PreH14 : (CityBoundsPartial h rows cols vertex direction low high )),
  TT && emp 
|--
  “ forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (((@replace_Znth Z) (vertex) (low) (l0))) (0)) = ((@Znth Z) (i) (l0) (0))) /\ (((@Znth Z) (i) (((@replace_Znth Z) (vertex) (high) (r0))) (0)) = ((@Znth Z) (i) (r0) (0))))) ”
  &&  “ (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (((@replace_Znth Z) (vertex) (low) (l0))) (0)) ((@Znth Z) (vertex) (((@replace_Znth Z) (vertex) (high) (r0))) (0)) ) ”
  &&  emp
).

Definition city_cell_bounds_return_wit_1_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z)  (PreH1 : (direction >= 4)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (((@Zlength Z) (l0)) = cells)) (PreH8 : (((@Zlength Z) (r0)) = cells)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < cells)) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH12 : (0 <= direction)) (PreH13 : (direction <= 4)) (PreH14 : (CityBoundsPartial h rows cols vertex direction low high )),
  forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (((@replace_Znth Z) (vertex) (low) (l0))) (0)) = ((@Znth Z) (i) (l0) (0))) /\ (((@Znth Z) (i) (((@replace_Znth Z) (vertex) (high) (r0))) (0)) = ((@Znth Z) (i) (r0) (0)))))
.

Definition city_cell_bounds_return_wit_1_split_goal_2 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (vertex: Z) (cells: Z) (direction: Z) (high: Z) (low: Z)  (PreH1 : (direction >= 4)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (((@Zlength Z) (l0)) = cells)) (PreH8 : (((@Zlength Z) (r0)) = cells)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < cells)) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH12 : (0 <= direction)) (PreH13 : (direction <= 4)) (PreH14 : (CityBoundsPartial h rows cols vertex direction low high )),
  (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (((@replace_Znth Z) (vertex) (low) (l0))) (0)) ((@Znth Z) (vertex) (((@replace_Znth Z) (vertex) (high) (r0))) (0)) )
.

Definition city_cell_bounds_partial_solve_wit_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z)  (PreH1 : (direction < 4)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (((@Zlength Z) (l0)) = cells)) (PreH8 : (((@Zlength Z) (r0)) = cells)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < cells)) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH12 : (0 <= direction)) (PreH13 : (direction <= 4)) (PreH14 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < (rows * cols )) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction < 4) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
.

Definition city_cell_bounds_partial_solve_wit_2 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : (((@Zlength Z) (l0)) = cells)) (PreH12 : (((@Zlength Z) (r0)) = cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex < cells)) (PreH15 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH16 : (0 <= direction)) (PreH17 : (direction <= 4)) (PreH18 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((height + (retval * sizeof(INT)))) # Int  |-> (Znth retval h 0))
  **  (IntArray.missing_i height retval 0 (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
.

Definition city_cell_bounds_partial_solve_wit_3 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH3 : ((-1) <= retval)) (PreH4 : (retval < (rows * cols ))) (PreH5 : (direction < 4)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (cells = (rows * cols ))) (PreH11 : (((@Zlength Z) (l0)) = cells)) (PreH12 : (((@Zlength Z) (r0)) = cells)) (PreH13 : (0 <= vertex)) (PreH14 : (vertex < cells)) (PreH15 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH16 : (0 <= direction)) (PreH17 : (direction <= 4)) (PreH18 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((height + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex h 0))
  **  (IntArray.missing_i height vertex 0 (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
.

Definition city_cell_bounds_partial_solve_wit_4 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH2 : (retval >= 0)) (PreH3 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH4 : ((-1) <= retval)) (PreH5 : (retval < (rows * cols ))) (PreH6 : (direction < 4)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (((@Zlength Z) (l0)) = cells)) (PreH13 : (((@Zlength Z) (r0)) = cells)) (PreH14 : (0 <= vertex)) (PreH15 : (vertex < cells)) (PreH16 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH17 : (0 <= direction)) (PreH18 : (direction <= 4)) (PreH19 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ ((Znth retval h 0) < (Znth vertex h 0)) ”
  &&  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((left + (retval * sizeof(INT)))) # Int  |-> (Znth retval l0 0))
  **  (IntArray.missing_i left retval 0 (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full right (rows * cols ) r0 )
.

Definition city_cell_bounds_partial_solve_wit_5 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval l0 0) < low)) (PreH2 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH3 : (retval >= 0)) (PreH4 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH5 : ((-1) <= retval)) (PreH6 : (retval < (rows * cols ))) (PreH7 : (direction < 4)) (PreH8 : (1 <= rows)) (PreH9 : (rows <= 500)) (PreH10 : (1 <= cols)) (PreH11 : (cols <= 500)) (PreH12 : (cells = (rows * cols ))) (PreH13 : (((@Zlength Z) (l0)) = cells)) (PreH14 : (((@Zlength Z) (r0)) = cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ ((Znth retval l0 0) < low) ”
  &&  “ ((Znth retval h 0) < (Znth vertex h 0)) ”
  &&  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((left + (retval * sizeof(INT)))) # Int  |-> (Znth retval l0 0))
  **  (IntArray.missing_i left retval 0 (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full right (rows * cols ) r0 )
.

Definition city_cell_bounds_partial_solve_wit_6 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval l0 0) < low)) (PreH2 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH3 : (retval >= 0)) (PreH4 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH5 : ((-1) <= retval)) (PreH6 : (retval < (rows * cols ))) (PreH7 : (direction < 4)) (PreH8 : (1 <= rows)) (PreH9 : (rows <= 500)) (PreH10 : (1 <= cols)) (PreH11 : (cols <= 500)) (PreH12 : (cells = (rows * cols ))) (PreH13 : (((@Zlength Z) (l0)) = cells)) (PreH14 : (((@Zlength Z) (r0)) = cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ ((Znth retval l0 0) < low) ”
  &&  “ ((Znth retval h 0) < (Znth vertex h 0)) ”
  &&  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((right + (retval * sizeof(INT)))) # Int  |-> (Znth retval r0 0))
  **  (IntArray.missing_i right retval 0 (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
.

Definition city_cell_bounds_partial_solve_wit_7 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval l0 0) >= low)) (PreH2 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH3 : (retval >= 0)) (PreH4 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH5 : ((-1) <= retval)) (PreH6 : (retval < (rows * cols ))) (PreH7 : (direction < 4)) (PreH8 : (1 <= rows)) (PreH9 : (rows <= 500)) (PreH10 : (1 <= cols)) (PreH11 : (cols <= 500)) (PreH12 : (cells = (rows * cols ))) (PreH13 : (((@Zlength Z) (l0)) = cells)) (PreH14 : (((@Zlength Z) (r0)) = cells)) (PreH15 : (0 <= vertex)) (PreH16 : (vertex < cells)) (PreH17 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH18 : (0 <= direction)) (PreH19 : (direction <= 4)) (PreH20 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ ((Znth retval l0 0) >= low) ”
  &&  “ ((Znth retval h 0) < (Znth vertex h 0)) ”
  &&  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((right + (retval * sizeof(INT)))) # Int  |-> (Znth retval r0 0))
  **  (IntArray.missing_i right retval 0 (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
.

Definition city_cell_bounds_partial_solve_wit_8 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) > high)) (PreH2 : ((Znth retval l0 0) < low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
|--
  “ ((Znth retval r0 0) > high) ”
  &&  “ ((Znth retval l0 0) < low) ”
  &&  “ ((Znth retval h 0) < (Znth vertex h 0)) ”
  &&  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((right + (retval * sizeof(INT)))) # Int  |-> (Znth retval r0 0))
  **  (IntArray.missing_i right retval 0 (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
.

Definition city_cell_bounds_partial_solve_wit_9 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z) (retval: Z)  (PreH1 : ((Znth retval r0 0) > high)) (PreH2 : ((Znth retval l0 0) >= low)) (PreH3 : ((Znth retval h 0) < (Znth vertex h 0))) (PreH4 : (retval >= 0)) (PreH5 : (retval = (CityNeighbor (rows) (cols) (vertex) (direction)))) (PreH6 : ((-1) <= retval)) (PreH7 : (retval < (rows * cols ))) (PreH8 : (direction < 4)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (((@Zlength Z) (l0)) = cells)) (PreH15 : (((@Zlength Z) (r0)) = cells)) (PreH16 : (0 <= vertex)) (PreH17 : (vertex < cells)) (PreH18 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH19 : (0 <= direction)) (PreH20 : (direction <= 4)) (PreH21 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
|--
  “ ((Znth retval r0 0) > high) ”
  &&  “ ((Znth retval l0 0) >= low) ”
  &&  “ ((Znth retval h 0) < (Znth vertex h 0)) ”
  &&  “ (retval >= 0) ”
  &&  “ (retval = (CityNeighbor (rows) (cols) (vertex) (direction))) ”
  &&  “ ((-1) <= retval) ”
  &&  “ (retval < (rows * cols )) ”
  &&  “ (direction < 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((right + (retval * sizeof(INT)))) # Int  |-> (Znth retval r0 0))
  **  (IntArray.missing_i right retval 0 (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
.

Definition city_cell_bounds_partial_solve_wit_10 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z)  (PreH1 : (direction >= 4)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (((@Zlength Z) (l0)) = cells)) (PreH8 : (((@Zlength Z) (r0)) = cells)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < cells)) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH12 : (0 <= direction)) (PreH13 : (direction <= 4)) (PreH14 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (direction >= 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((left + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i left vertex 0 (rows * cols ) l0 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full right (rows * cols ) r0 )
.

Definition city_cell_bounds_partial_solve_wit_11 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (vertex: Z) (left: Z) (right: Z) (cells: Z) (direction: Z) (high: Z) (low: Z)  (PreH1 : (direction >= 4)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (((@Zlength Z) (l0)) = cells)) (PreH8 : (((@Zlength Z) (r0)) = cells)) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < cells)) (PreH11 : (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) )) (PreH12 : (0 <= direction)) (PreH13 : (direction <= 4)) (PreH14 : (CityBoundsPartial h rows cols vertex direction low high )),
  (IntArray.full left (rows * cols ) ((@replace_Znth Z) (vertex) (low) (l0)) )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (direction >= 4) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (((@Zlength Z) (l0)) = cells) ”
  &&  “ (((@Zlength Z) (r0)) = cells) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBoundsBelow h l0 r0 rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (0 <= direction) ”
  &&  “ (direction <= 4) ”
  &&  “ (CityBoundsPartial h rows cols vertex direction low high ) ”
  &&  (((right + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i right vertex 0 (rows * cols ) r0 )
  **  (IntArray.full left (rows * cols ) ((@replace_Znth Z) (vertex) (low) (l0)) )
  **  (IntArray.full height (rows * cols ) h )
.

(*----- Function city_bounds -----*)

Definition city_bounds_safety_wit_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (1 <= max_height)) (PreH6 : (max_height <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "cells" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition city_bounds_safety_wit_2 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (CityBuckets h b p (rows * cols ) max_height (rows * cols ) )) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (1 <= max_height)) (PreH7 : (max_height <= 1000000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "level" ) )) # Int  |->_)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_bounds_safety_wit_3 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cells = (rows * cols ))) (PreH6 : (1 <= max_height)) (PreH7 : (max_height <= 1000000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH9 : (0 <= level)) (PreH10 : (level <= max_height)) (PreH11 : ((-1) <= vertex)) (PreH12 : (vertex < cells)) (PreH13 : (CityBuckets h b p cells max_height cells )) (PreH14 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH15 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_bounds_safety_wit_4 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex < 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= max_height)) (PreH12 : ((-1) <= vertex)) (PreH13 : (vertex < cells)) (PreH14 : (CityBuckets h b p cells max_height cells )) (PreH15 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH16 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ ((level + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition city_bounds_safety_wit_5 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex < 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= max_height)) (PreH12 : ((-1) <= vertex)) (PreH13 : (vertex < cells)) (PreH14 : (CityBuckets h b p cells max_height cells )) (PreH15 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH16 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_bounds_entail_wit_1 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (CityBuckets h b p (rows * cols ) max_height (rows * cols ) )) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (1 <= max_height)) (PreH7 : (max_height <= 1000000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "level" ) )) # Int  |-> 0)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
|--
  EX (cells: Z)  (level: Z)  (l: (@list Z))  (r: (@list Z))  (b_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level) ”
  &&  “ (level <= (max_height + 1 )) ”
  &&  “ (CityBuckets h b_2 p_2 cells max_height cells ) ”
  &&  “ (CityBoundsBelow h l r rows cols level ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous (rows * cols ) p_2 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH5 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH6 : (CityBuckets h b p (rows * cols ) max_height (rows * cols ) )) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (1 <= max_height)) (PreH12 : (max_height <= 1000000)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  TT && emp 
|--
  “ (CityBoundsBelow h l0 r0 rows cols 0 ) ”
  &&  emp
).

Definition city_bounds_entail_wit_1_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH5 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH6 : (CityBuckets h b p (rows * cols ) max_height (rows * cols ) )) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (1 <= max_height)) (PreH12 : (max_height <= 1000000)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (CityBoundsBelow h l0 r0 rows cols 0 )
.

Definition city_bounds_entail_wit_2 :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (level <= max_height)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= (max_height + 1 ))) (PreH12 : (CityBuckets h b p cells max_height cells )) (PreH13 : (CityBoundsBelow h l r rows cols level )),
  (IntArray.full bucket_head (max_height + 1 ) b )
  **  ((( &( "vertex" ) )) # Int  |-> (Znth level b 0))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full previous (rows * cols ) p )
|--
  EX (cells_2: Z)  (level_2: Z)  (vertex: Z)  (l_2: (@list Z))  (r_2: (@list Z))  (b_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level_2) ”
  &&  “ (level_2 <= max_height) ”
  &&  “ ((-1) <= vertex) ”
  &&  “ (vertex < cells_2) ”
  &&  “ (CityBuckets h b_2 p_2 cells_2 max_height cells_2 ) ”
  &&  “ ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level_2)) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < cells_2)) /\ ((((@Znth Z) (i) (h) (0)) < level_2) \/ ((((@Znth Z) (i) (h) (0)) = level_2) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l_2) (0)) ((@Znth Z) (i) (r_2) (0)) )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "level" ) )) # Int  |-> level_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l_2 )
  **  (IntArray.full right (rows * cols ) r_2 )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous (rows * cols ) p_2 )
) \/
(
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH6 : (level <= max_height)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (1 <= max_height)) (PreH13 : (max_height <= 1000000)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH15 : (0 <= level)) (PreH16 : (level <= (max_height + 1 ))) (PreH17 : (CityBuckets h b p cells max_height cells )) (PreH18 : (CityBoundsBelow h l r rows cols level )),
  TT && emp 
|--
  “ forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ ((Znth level b 0) < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) )) ”
  &&  “ (((Znth level b 0) >= 0) -> (((@Znth Z) ((Znth level b 0)) (h) (0)) = level)) ”
  &&  “ ((Znth level b 0) < (rows * cols )) ”
  &&  “ ((-1) <= (Znth level b 0)) ”
  &&  emp
).

Definition city_bounds_entail_wit_2_split_goal_1 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH6 : (level <= max_height)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (1 <= max_height)) (PreH13 : (max_height <= 1000000)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH15 : (0 <= level)) (PreH16 : (level <= (max_height + 1 ))) (PreH17 : (CityBuckets h b p cells max_height cells )) (PreH18 : (CityBoundsBelow h l r rows cols level )),
  forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ ((Znth level b 0) < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))
.

Definition city_bounds_entail_wit_2_split_goal_2 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH6 : (level <= max_height)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (1 <= max_height)) (PreH13 : (max_height <= 1000000)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH15 : (0 <= level)) (PreH16 : (level <= (max_height + 1 ))) (PreH17 : (CityBuckets h b p cells max_height cells )) (PreH18 : (CityBoundsBelow h l r rows cols level )),
  (((Znth level b 0) >= 0) -> (((@Znth Z) ((Znth level b 0)) (h) (0)) = level))
.

Definition city_bounds_entail_wit_2_split_goal_3 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH6 : (level <= max_height)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (1 <= max_height)) (PreH13 : (max_height <= 1000000)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH15 : (0 <= level)) (PreH16 : (level <= (max_height + 1 ))) (PreH17 : (CityBuckets h b p cells max_height cells )) (PreH18 : (CityBoundsBelow h l r rows cols level )),
  ((Znth level b 0) < (rows * cols ))
.

Definition city_bounds_entail_wit_2_split_goal_4 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH6 : (level <= max_height)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (1 <= max_height)) (PreH13 : (max_height <= 1000000)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH15 : (0 <= level)) (PreH16 : (level <= (max_height + 1 ))) (PreH17 : (CityBuckets h b p cells max_height cells )) (PreH18 : (CityBoundsBelow h l r rows cols level )),
  ((-1) <= (Znth level b 0))
.

Definition city_bounds_entail_wit_3 :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (l_2: (@list Z)) (r_2: (@list Z))  (PreH1 : (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l_2) (0)) ((@Znth Z) (vertex) (r_2) (0)) )) (PreH2 : forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l_2) (0)) = ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (r_2) (0)) = ((@Znth Z) (i) (r) (0)))))) (PreH3 : (vertex >= 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (cells = (rows * cols ))) (PreH9 : (1 <= max_height)) (PreH10 : (max_height <= 1000000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH12 : (0 <= level)) (PreH13 : (level <= max_height)) (PreH14 : ((-1) <= vertex)) (PreH15 : (vertex < cells)) (PreH16 : (CityBuckets h b p cells max_height cells )) (PreH17 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH18 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l_2 )
  **  (IntArray.full right (rows * cols ) r_2 )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> (Znth vertex p 0))
  **  (IntArray.full bucket_head (max_height + 1 ) b )
|--
  EX (cells_2: Z)  (level_2: Z)  (vertex_2: Z)  (l_3: (@list Z))  (r_3: (@list Z))  (b_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level_2) ”
  &&  “ (level_2 <= max_height) ”
  &&  “ ((-1) <= vertex_2) ”
  &&  “ (vertex_2 < cells_2) ”
  &&  “ (CityBuckets h b_2 p_2 cells_2 max_height cells_2 ) ”
  &&  “ ((vertex_2 >= 0) -> (((@Znth Z) (vertex_2) (h) (0)) = level_2)) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < cells_2)) /\ ((((@Znth Z) (i) (h) (0)) < level_2) \/ ((((@Znth Z) (i) (h) (0)) = level_2) /\ (vertex_2 < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l_3) (0)) ((@Znth Z) (i) (r_3) (0)) )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "level" ) )) # Int  |-> level_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l_3 )
  **  (IntArray.full right (rows * cols ) r_3 )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous (rows * cols ) p_2 )
) \/
(
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (l_2: (@list Z)) (r_2: (@list Z))  (PreH1 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH2 : (((@Zlength Z) (r_2)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l_2)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH6 : (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l_2) (0)) ((@Znth Z) (vertex) (r_2) (0)) )) (PreH7 : forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l_2) (0)) = ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (r_2) (0)) = ((@Znth Z) (i) (r) (0)))))) (PreH8 : (vertex >= 0)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (1 <= max_height)) (PreH15 : (max_height <= 1000000)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH17 : (0 <= level)) (PreH18 : (level <= max_height)) (PreH19 : ((-1) <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBuckets h b p cells max_height cells )) (PreH22 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH23 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  TT && emp 
|--
  “ forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ ((Znth vertex p 0) < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l_2) (0)) ((@Znth Z) (i) (r_2) (0)) )) ”
  &&  “ (((Znth vertex p 0) >= 0) -> (((@Znth Z) ((Znth vertex p 0)) (h) (0)) = level)) ”
  &&  “ ((Znth vertex p 0) < (rows * cols )) ”
  &&  “ ((-1) <= (Znth vertex p 0)) ”
  &&  emp
).

Definition city_bounds_entail_wit_3_split_goal_1 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (l_2: (@list Z)) (r_2: (@list Z))  (PreH1 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH2 : (((@Zlength Z) (r_2)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l_2)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH6 : (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l_2) (0)) ((@Znth Z) (vertex) (r_2) (0)) )) (PreH7 : forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l_2) (0)) = ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (r_2) (0)) = ((@Znth Z) (i) (r) (0)))))) (PreH8 : (vertex >= 0)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (1 <= max_height)) (PreH15 : (max_height <= 1000000)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH17 : (0 <= level)) (PreH18 : (level <= max_height)) (PreH19 : ((-1) <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBuckets h b p cells max_height cells )) (PreH22 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH23 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ ((Znth vertex p 0) < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l_2) (0)) ((@Znth Z) (i) (r_2) (0)) ))
.

Definition city_bounds_entail_wit_3_split_goal_2 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (l_2: (@list Z)) (r_2: (@list Z))  (PreH1 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH2 : (((@Zlength Z) (r_2)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l_2)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH6 : (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l_2) (0)) ((@Znth Z) (vertex) (r_2) (0)) )) (PreH7 : forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l_2) (0)) = ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (r_2) (0)) = ((@Znth Z) (i) (r) (0)))))) (PreH8 : (vertex >= 0)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (1 <= max_height)) (PreH15 : (max_height <= 1000000)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH17 : (0 <= level)) (PreH18 : (level <= max_height)) (PreH19 : ((-1) <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBuckets h b p cells max_height cells )) (PreH22 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH23 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  (((Znth vertex p 0) >= 0) -> (((@Znth Z) ((Znth vertex p 0)) (h) (0)) = level))
.

Definition city_bounds_entail_wit_3_split_goal_3 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (l_2: (@list Z)) (r_2: (@list Z))  (PreH1 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH2 : (((@Zlength Z) (r_2)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l_2)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH6 : (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l_2) (0)) ((@Znth Z) (vertex) (r_2) (0)) )) (PreH7 : forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l_2) (0)) = ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (r_2) (0)) = ((@Znth Z) (i) (r) (0)))))) (PreH8 : (vertex >= 0)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (1 <= max_height)) (PreH15 : (max_height <= 1000000)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH17 : (0 <= level)) (PreH18 : (level <= max_height)) (PreH19 : ((-1) <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBuckets h b p cells max_height cells )) (PreH22 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH23 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  ((Znth vertex p 0) < (rows * cols ))
.

Definition city_bounds_entail_wit_3_split_goal_4 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (l_2: (@list Z)) (r_2: (@list Z))  (PreH1 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH2 : (((@Zlength Z) (r_2)) = (rows * cols ))) (PreH3 : (((@Zlength Z) (l_2)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH6 : (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l_2) (0)) ((@Znth Z) (vertex) (r_2) (0)) )) (PreH7 : forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l_2) (0)) = ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (r_2) (0)) = ((@Znth Z) (i) (r) (0)))))) (PreH8 : (vertex >= 0)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : (cells = (rows * cols ))) (PreH14 : (1 <= max_height)) (PreH15 : (max_height <= 1000000)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH17 : (0 <= level)) (PreH18 : (level <= max_height)) (PreH19 : ((-1) <= vertex)) (PreH20 : (vertex < cells)) (PreH21 : (CityBuckets h b p cells max_height cells )) (PreH22 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH23 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  ((-1) <= (Znth vertex p 0))
.

Definition city_bounds_entail_wit_4 :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex < 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= max_height)) (PreH12 : ((-1) <= vertex)) (PreH13 : (vertex < cells)) (PreH14 : (CityBuckets h b p cells max_height cells )) (PreH15 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH16 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  EX (cells_2: Z)  (level_2: Z)  (l_2: (@list Z))  (r_2: (@list Z))  (b_2: (@list Z))  (p_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells_2 = (rows * cols )) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level_2) ”
  &&  “ (level_2 <= (max_height + 1 )) ”
  &&  “ (CityBuckets h b_2 p_2 cells_2 max_height cells_2 ) ”
  &&  “ (CityBoundsBelow h l_2 r_2 rows cols level_2 ) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells_2)
  **  ((( &( "level" ) )) # Int  |-> level_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l_2 )
  **  (IntArray.full right (rows * cols ) r_2 )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous (rows * cols ) p_2 )
) \/
(
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH6 : (vertex < 0)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (1 <= max_height)) (PreH13 : (max_height <= 1000000)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH15 : (0 <= level)) (PreH16 : (level <= max_height)) (PreH17 : ((-1) <= vertex)) (PreH18 : (vertex < cells)) (PreH19 : (CityBuckets h b p cells max_height cells )) (PreH20 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH21 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  TT && emp 
|--
  “ (CityBoundsBelow h l r rows cols (level + 1 ) ) ”
  &&  emp
).

Definition city_bounds_entail_wit_4_split_goal_1 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH6 : (vertex < 0)) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (cells = (rows * cols ))) (PreH12 : (1 <= max_height)) (PreH13 : (max_height <= 1000000)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH15 : (0 <= level)) (PreH16 : (level <= max_height)) (PreH17 : ((-1) <= vertex)) (PreH18 : (vertex < cells)) (PreH19 : (CityBuckets h b p cells max_height cells )) (PreH20 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH21 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  (CityBoundsBelow h l r rows cols (level + 1 ) )
.

Definition city_bounds_return_wit_1 :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (level > max_height)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= (max_height + 1 ))) (PreH12 : (CityBuckets h b p cells max_height cells )) (PreH13 : (CityBoundsBelow h l r rows cols level )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  EX (l_2: (@list Z))  (r_2: (@list Z))  (b_2: (@list Z))  (p_2: (@list Z)) ,
  “ (CityBoundsTable h l_2 r_2 rows cols ) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l_2 )
  **  (IntArray.full right (rows * cols ) r_2 )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous (rows * cols ) p_2 )
) \/
(
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (level > max_height)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= (max_height + 1 ))) (PreH12 : (CityBuckets h b p cells max_height cells )) (PreH13 : (CityBoundsBelow h l r rows cols level )),
  TT && emp 
|--
  “ (CityBoundsTable h l r rows cols ) ”
  &&  emp
).

Definition city_bounds_return_wit_1_split_goal_1 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (level > max_height)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= (max_height + 1 ))) (PreH12 : (CityBuckets h b p cells max_height cells )) (PreH13 : (CityBoundsBelow h l r rows cols level )),
  (CityBoundsTable h l r rows cols )
.

Definition city_bounds_partial_solve_wit_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (1 <= max_height)) (PreH6 : (max_height <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  “ (1 <= (rows * cols )) ”
  &&  “ ((rows * cols ) <= 250000) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
.

Definition city_bounds_partial_solve_wit_2 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (level <= max_height)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= (max_height + 1 ))) (PreH12 : (CityBuckets h b p cells max_height cells )) (PreH13 : (CityBoundsBelow h l r rows cols level )),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ (level <= max_height) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level) ”
  &&  “ (level <= (max_height + 1 )) ”
  &&  “ (CityBuckets h b p cells max_height cells ) ”
  &&  “ (CityBoundsBelow h l r rows cols level ) ”
  &&  (((bucket_head + (level * sizeof(INT)))) # Int  |-> (Znth level b 0))
  **  (IntArray.missing_i bucket_head level 0 (max_height + 1 ) b )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full previous (rows * cols ) p )
.

Definition city_bounds_partial_solve_wit_3_pure :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex >= 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= max_height)) (PreH12 : ((-1) <= vertex)) (PreH13 : (vertex < cells)) (PreH14 : (CityBuckets h b p cells max_height cells )) (PreH15 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH16 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ (CityBoundsBelow h l r rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
) \/
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex <= INT_MAX)) (PreH2 : (level <= INT_MAX)) (PreH3 : (cells <= INT_MAX)) (PreH4 : (max_height <= INT_MAX)) (PreH5 : (cols <= INT_MAX)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (vertex >= INT_MIN)) (PreH8 : (level >= INT_MIN)) (PreH9 : (cells >= INT_MIN)) (PreH10 : (max_height >= INT_MIN)) (PreH11 : (cols >= INT_MIN)) (PreH12 : (rows >= INT_MIN)) (PreH13 : (vertex >= 0)) (PreH14 : (1 <= rows)) (PreH15 : (rows <= 500)) (PreH16 : (1 <= cols)) (PreH17 : (cols <= 500)) (PreH18 : (cells = (rows * cols ))) (PreH19 : (1 <= max_height)) (PreH20 : (max_height <= 1000000)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH22 : (0 <= level)) (PreH23 : (level <= max_height)) (PreH24 : ((-1) <= vertex)) (PreH25 : (vertex < cells)) (PreH26 : (CityBuckets h b p cells max_height cells )) (PreH27 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH28 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ (CityBoundsBelow h l r rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
).

Definition city_bounds_partial_solve_wit_3_pure_split_goal_1 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex <= INT_MAX)) (PreH2 : (level <= INT_MAX)) (PreH3 : (cells <= INT_MAX)) (PreH4 : (max_height <= INT_MAX)) (PreH5 : (cols <= INT_MAX)) (PreH6 : (rows <= INT_MAX)) (PreH7 : (vertex >= INT_MIN)) (PreH8 : (level >= INT_MIN)) (PreH9 : (cells >= INT_MIN)) (PreH10 : (max_height >= INT_MIN)) (PreH11 : (cols >= INT_MIN)) (PreH12 : (rows >= INT_MIN)) (PreH13 : (vertex >= 0)) (PreH14 : (1 <= rows)) (PreH15 : (rows <= 500)) (PreH16 : (1 <= cols)) (PreH17 : (cols <= 500)) (PreH18 : (cells = (rows * cols ))) (PreH19 : (1 <= max_height)) (PreH20 : (max_height <= 1000000)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH22 : (0 <= level)) (PreH23 : (level <= max_height)) (PreH24 : ((-1) <= vertex)) (PreH25 : (vertex < cells)) (PreH26 : (CityBuckets h b p cells max_height cells )) (PreH27 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH28 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ (CityBoundsBelow h l r rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
.

Definition city_bounds_partial_solve_wit_3_aux :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (vertex >= 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cells = (rows * cols ))) (PreH7 : (1 <= max_height)) (PreH8 : (max_height <= 1000000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH10 : (0 <= level)) (PreH11 : (level <= max_height)) (PreH12 : ((-1) <= vertex)) (PreH13 : (vertex < cells)) (PreH14 : (CityBuckets h b p cells max_height cells )) (PreH15 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH16 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < (rows * cols )) ”
  &&  “ (CityBoundsBelow h l r rows cols ((@Znth Z) (vertex) (h) (0)) ) ”
  &&  “ (vertex >= 0) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level) ”
  &&  “ (level <= max_height) ”
  &&  “ ((-1) <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBuckets h b p cells max_height cells ) ”
  &&  “ ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level)) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) )) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
.

Definition city_bounds_partial_solve_wit_3 := city_bounds_partial_solve_wit_3_pure -> city_bounds_partial_solve_wit_3_aux.

Definition city_bounds_partial_solve_wit_4 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (cells: Z) (level: Z) (vertex: Z) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (l_2: (@list Z)) (r_2: (@list Z))  (PreH1 : (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l_2) (0)) ((@Znth Z) (vertex) (r_2) (0)) )) (PreH2 : forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l_2) (0)) = ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (r_2) (0)) = ((@Znth Z) (i) (r) (0)))))) (PreH3 : (vertex >= 0)) (PreH4 : (1 <= rows)) (PreH5 : (rows <= 500)) (PreH6 : (1 <= cols)) (PreH7 : (cols <= 500)) (PreH8 : (cells = (rows * cols ))) (PreH9 : (1 <= max_height)) (PreH10 : (max_height <= 1000000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))) (PreH12 : (0 <= level)) (PreH13 : (level <= max_height)) (PreH14 : ((-1) <= vertex)) (PreH15 : (vertex < cells)) (PreH16 : (CityBuckets h b p cells max_height cells )) (PreH17 : ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level))) (PreH18 : forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) ))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l_2 )
  **  (IntArray.full right (rows * cols ) r_2 )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ (CityCellBounds h rows cols vertex ((@Znth Z) (vertex) (l_2) (0)) ((@Znth Z) (vertex) (r_2) (0)) ) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < (rows * cols ))) /\ (i <> vertex)) -> ((((@Znth Z) (i) (l_2) (0)) = ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (r_2) (0)) = ((@Znth Z) (i) (r) (0))))) ”
  &&  “ (vertex >= 0) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cells = (rows * cols )) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (0 <= level) ”
  &&  “ (level <= max_height) ”
  &&  “ ((-1) <= vertex) ”
  &&  “ (vertex < cells) ”
  &&  “ (CityBuckets h b p cells max_height cells ) ”
  &&  “ ((vertex >= 0) -> (((@Znth Z) (vertex) (h) (0)) = level)) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < cells)) /\ ((((@Znth Z) (i) (h) (0)) < level) \/ ((((@Znth Z) (i) (h) (0)) = level) /\ (vertex < i)))) -> (CityCellBounds h rows cols i ((@Znth Z) (i) (l) (0)) ((@Znth Z) (i) (r) (0)) )) ”
  &&  (((previous + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex p 0))
  **  (IntArray.missing_i previous vertex 0 (rows * cols ) p )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l_2 )
  **  (IntArray.full right (rows * cols ) r_2 )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
.

(*----- Function city_interval_cover -----*)

Definition city_interval_cover_safety_wit_1 :=
forall (l: (@list Z)) (r: (@list Z)) (old: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z)  (PreH1 : (1 <= cols)) (PreH2 : (cols <= 500)) (PreH3 : (cols <= cells)) (PreH4 : (cells <= 250000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH6 : (CityIntervalAvailable l r cols )),
  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_interval_cover_safety_wit_2 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (mask: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 0))) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )),
  ((( &( "covered" ) )) # Int  |->_)
  **  (IntArray.full selected cols mask )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_interval_cover_safety_wit_3 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (mask: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 0))) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )),
  ((( &( "factories" ) )) # Int  |->_)
  **  ((( &( "covered" ) )) # Int  |-> 0)
  **  (IntArray.full selected cols mask )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_interval_cover_safety_wit_4 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (mask: (@list Z))  (PreH1 : (covered < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered <= cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (CityGreedyFrontier l r mask cols covered factories )),
  ((( &( "best_source" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> covered)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_interval_cover_safety_wit_5 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (mask: (@list Z))  (PreH1 : (covered < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered <= cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (CityGreedyFrontier l r mask cols covered factories )),
  ((( &( "source" ) )) # Int  |->_)
  **  ((( &( "best_source" ) )) # Int  |-> 0)
  **  ((( &( "best" ) )) # Int  |-> covered)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_interval_cover_safety_wit_6 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source r 0) > best)) (PreH2 : ((Znth source l 0) <= covered)) (PreH3 : (source < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cols <= cells)) (PreH7 : (cells <= 250000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH9 : (CityIntervalAvailable l r cols )) (PreH10 : (0 <= covered)) (PreH11 : (covered < cols)) (PreH12 : (0 <= factories)) (PreH13 : (factories <= covered)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (covered <= best)) (PreH17 : (best <= cols)) (PreH18 : (0 <= best_source)) (PreH19 : (best_source < cols)) (PreH20 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH21 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH22 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full right cells r )
  **  (IntArray.full left cells l )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> (Znth source r 0))
  **  ((( &( "best_source" ) )) # Int  |-> source)
  **  (IntArray.full selected cols mask )
|--
  “ ((source + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (source + 1 )) ”
.

Definition city_interval_cover_safety_wit_7 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source r 0) > best)) (PreH2 : ((Znth source l 0) <= covered)) (PreH3 : (source < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cols <= cells)) (PreH7 : (cells <= 250000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH9 : (CityIntervalAvailable l r cols )) (PreH10 : (0 <= covered)) (PreH11 : (covered < cols)) (PreH12 : (0 <= factories)) (PreH13 : (factories <= covered)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (covered <= best)) (PreH17 : (best <= cols)) (PreH18 : (0 <= best_source)) (PreH19 : (best_source < cols)) (PreH20 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH21 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH22 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full right cells r )
  **  (IntArray.full left cells l )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> (Znth source r 0))
  **  ((( &( "best_source" ) )) # Int  |-> source)
  **  (IntArray.full selected cols mask )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_interval_cover_safety_wit_8 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source r 0) <= best)) (PreH2 : ((Znth source l 0) <= covered)) (PreH3 : (source < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cols <= cells)) (PreH7 : (cells <= 250000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH9 : (CityIntervalAvailable l r cols )) (PreH10 : (0 <= covered)) (PreH11 : (covered < cols)) (PreH12 : (0 <= factories)) (PreH13 : (factories <= covered)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (covered <= best)) (PreH17 : (best <= cols)) (PreH18 : (0 <= best_source)) (PreH19 : (best_source < cols)) (PreH20 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH21 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH22 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full right cells r )
  **  (IntArray.full left cells l )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full selected cols mask )
|--
  “ ((source + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (source + 1 )) ”
.

Definition city_interval_cover_safety_wit_9 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source r 0) <= best)) (PreH2 : ((Znth source l 0) <= covered)) (PreH3 : (source < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cols <= cells)) (PreH7 : (cells <= 250000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH9 : (CityIntervalAvailable l r cols )) (PreH10 : (0 <= covered)) (PreH11 : (covered < cols)) (PreH12 : (0 <= factories)) (PreH13 : (factories <= covered)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (covered <= best)) (PreH17 : (best <= cols)) (PreH18 : (0 <= best_source)) (PreH19 : (best_source < cols)) (PreH20 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH21 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH22 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full right cells r )
  **  (IntArray.full left cells l )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full selected cols mask )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_interval_cover_safety_wit_10 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source l 0) > covered)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cols <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH8 : (CityIntervalAvailable l r cols )) (PreH9 : (0 <= covered)) (PreH10 : (covered < cols)) (PreH11 : (0 <= factories)) (PreH12 : (factories <= covered)) (PreH13 : (0 <= source)) (PreH14 : (source <= cols)) (PreH15 : (covered <= best)) (PreH16 : (best <= cols)) (PreH17 : (0 <= best_source)) (PreH18 : (best_source < cols)) (PreH19 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH20 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH21 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full left cells l )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  “ ((source + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (source + 1 )) ”
.

Definition city_interval_cover_safety_wit_11 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source l 0) > covered)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cols <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH8 : (CityIntervalAvailable l r cols )) (PreH9 : (0 <= covered)) (PreH10 : (covered < cols)) (PreH11 : (0 <= factories)) (PreH12 : (factories <= covered)) (PreH13 : (0 <= source)) (PreH14 : (source <= cols)) (PreH15 : (covered <= best)) (PreH16 : (best <= cols)) (PreH17 : (0 <= best_source)) (PreH18 : (best_source < cols)) (PreH19 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH20 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH21 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full left cells l )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_interval_cover_safety_wit_12 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered < cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (0 <= source)) (PreH13 : (source <= cols)) (PreH14 : (covered <= best)) (PreH15 : (best <= cols)) (PreH16 : (0 <= best_source)) (PreH17 : (best_source < cols)) (PreH18 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH19 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH20 : (CityGreedyFrontier l r mask cols covered factories )),
  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_interval_cover_safety_wit_13 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered < cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (0 <= source)) (PreH13 : (source <= cols)) (PreH14 : (covered <= best)) (PreH15 : (best <= cols)) (PreH16 : (0 <= best_source)) (PreH17 : (best_source < cols)) (PreH18 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH19 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH20 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full selected cols ((@replace_Znth Z) (best_source) (1) (mask)) )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
|--
  “ ((factories + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (factories + 1 )) ”
.

Definition city_interval_cover_safety_wit_14 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered < cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (0 <= source)) (PreH13 : (source <= cols)) (PreH14 : (covered <= best)) (PreH15 : (best <= cols)) (PreH16 : (0 <= best_source)) (PreH17 : (best_source < cols)) (PreH18 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH19 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH20 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full selected cols ((@replace_Znth Z) (best_source) (1) (mask)) )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_interval_cover_entail_wit_1 :=
(
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (mask: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 0))) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )),
  ((( &( "factories" ) )) # Int  |-> 0)
  **  ((( &( "covered" ) )) # Int  |-> 0)
  **  (IntArray.full selected cols mask )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
|--
  EX (covered: Z)  (factories: Z)  (mask_2: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered <= cols) ”
  &&  “ (0 <= factories) ”
  &&  “ (factories <= covered) ”
  &&  “ (CityGreedyFrontier l r mask_2 cols covered factories ) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask_2 )
) \/
(
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (r)) = cells)) (PreH2 : (((@Zlength Z) (l)) = cells)) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 0))) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )),
  TT && emp 
|--
  “ (CityGreedyFrontier l r mask cols 0 0 ) ”
  &&  emp
).

Definition city_interval_cover_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (r)) = cells)) (PreH2 : (((@Zlength Z) (l)) = cells)) (PreH3 : (((@Zlength Z) (mask)) = cols)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 0))) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )),
  (CityGreedyFrontier l r mask cols 0 0 )
.

Definition city_interval_cover_entail_wit_2 :=
(
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (mask: (@list Z))  (PreH1 : (covered < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered <= cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (CityGreedyFrontier l r mask cols covered factories )),
  ((( &( "source" ) )) # Int  |-> 0)
  **  ((( &( "best_source" ) )) # Int  |-> 0)
  **  ((( &( "best" ) )) # Int  |-> covered)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  EX (covered_2: Z)  (factories_2: Z)  (source: Z)  (best: Z)  (best_source: Z)  (mask_2: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered_2) ”
  &&  “ (covered_2 < cols) ”
  &&  “ (0 <= factories_2) ”
  &&  “ (factories_2 <= covered_2) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (covered_2 <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (0 <= best_source) ”
  &&  “ (best_source < cols) ”
  &&  “ ((best > covered_2) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered_2)) /\ (((@Znth Z) (best_source) (r) (0)) = best))) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered_2)) -> (((@Znth Z) (i) (r) (0)) <= best)) ”
  &&  “ (CityGreedyFrontier l r mask_2 cols covered_2 factories_2 ) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered_2)
  **  ((( &( "factories" ) )) # Int  |-> factories_2)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask_2 )
) \/
(
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (r)) = cells)) (PreH3 : (((@Zlength Z) (l)) = cells)) (PreH4 : (covered < cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )) (PreH11 : (0 <= covered)) (PreH12 : (covered <= cols)) (PreH13 : (0 <= factories)) (PreH14 : (factories <= covered)) (PreH15 : (CityGreedyFrontier l r mask cols covered factories )),
  TT && emp 
|--
  “ forall (i : Z), ((((0 <= i) /\ (i < 0)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= covered)) ”
  &&  emp
).

Definition city_interval_cover_entail_wit_2_split_goal_1 :=
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (r)) = cells)) (PreH3 : (((@Zlength Z) (l)) = cells)) (PreH4 : (covered < cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )) (PreH11 : (0 <= covered)) (PreH12 : (covered <= cols)) (PreH13 : (0 <= factories)) (PreH14 : (factories <= covered)) (PreH15 : (CityGreedyFrontier l r mask cols covered factories )),
  forall (i : Z), ((((0 <= i) /\ (i < 0)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= covered))
.

Definition city_interval_cover_entail_wit_3_1 :=
(
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source r 0) > best)) (PreH2 : ((Znth source l 0) <= covered)) (PreH3 : (source < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cols <= cells)) (PreH7 : (cells <= 250000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH9 : (CityIntervalAvailable l r cols )) (PreH10 : (0 <= covered)) (PreH11 : (covered < cols)) (PreH12 : (0 <= factories)) (PreH13 : (factories <= covered)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (covered <= best)) (PreH17 : (best <= cols)) (PreH18 : (0 <= best_source)) (PreH19 : (best_source < cols)) (PreH20 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH21 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH22 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full right cells r )
  **  (IntArray.full left cells l )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> (source + 1 ))
  **  ((( &( "best" ) )) # Int  |-> (Znth source r 0))
  **  ((( &( "best_source" ) )) # Int  |-> source)
  **  (IntArray.full selected cols mask )
|--
  EX (covered_2: Z)  (factories_2: Z)  (source_2: Z)  (best_2: Z)  (best_source_2: Z)  (mask_2: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered_2) ”
  &&  “ (covered_2 < cols) ”
  &&  “ (0 <= factories_2) ”
  &&  “ (factories_2 <= covered_2) ”
  &&  “ (0 <= source_2) ”
  &&  “ (source_2 <= cols) ”
  &&  “ (covered_2 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (0 <= best_source_2) ”
  &&  “ (best_source_2 < cols) ”
  &&  “ ((best_2 > covered_2) -> (((best_source_2 < source_2) /\ (((@Znth Z) (best_source_2) (l) (0)) <= covered_2)) /\ (((@Znth Z) (best_source_2) (r) (0)) = best_2))) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < source_2)) /\ (((@Znth Z) (i) (l) (0)) <= covered_2)) -> (((@Znth Z) (i) (r) (0)) <= best_2)) ”
  &&  “ (CityGreedyFrontier l r mask_2 cols covered_2 factories_2 ) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered_2)
  **  ((( &( "factories" ) )) # Int  |-> factories_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "best_source" ) )) # Int  |-> best_source_2)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask_2 )
) \/
(
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (l)) = cells)) (PreH3 : (((@Zlength Z) (r)) = cells)) (PreH4 : ((Znth source r 0) > best)) (PreH5 : ((Znth source l 0) <= covered)) (PreH6 : (source < cols)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cols <= cells)) (PreH10 : (cells <= 250000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH12 : (CityIntervalAvailable l r cols )) (PreH13 : (0 <= covered)) (PreH14 : (covered < cols)) (PreH15 : (0 <= factories)) (PreH16 : (factories <= covered)) (PreH17 : (0 <= source)) (PreH18 : (source <= cols)) (PreH19 : (covered <= best)) (PreH20 : (best <= cols)) (PreH21 : (0 <= best_source)) (PreH22 : (best_source < cols)) (PreH23 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH24 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH25 : (CityGreedyFrontier l r mask cols covered factories )),
  TT && emp 
|--
  “ forall (i : Z), ((((0 <= i) /\ (i < (source + 1 ))) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= (Znth source r 0))) ”
  &&  “ ((Znth source r 0) <= cols) ”
  &&  emp
).

Definition city_interval_cover_entail_wit_3_1_split_goal_1 :=
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (l)) = cells)) (PreH3 : (((@Zlength Z) (r)) = cells)) (PreH4 : ((Znth source r 0) > best)) (PreH5 : ((Znth source l 0) <= covered)) (PreH6 : (source < cols)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cols <= cells)) (PreH10 : (cells <= 250000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH12 : (CityIntervalAvailable l r cols )) (PreH13 : (0 <= covered)) (PreH14 : (covered < cols)) (PreH15 : (0 <= factories)) (PreH16 : (factories <= covered)) (PreH17 : (0 <= source)) (PreH18 : (source <= cols)) (PreH19 : (covered <= best)) (PreH20 : (best <= cols)) (PreH21 : (0 <= best_source)) (PreH22 : (best_source < cols)) (PreH23 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH24 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH25 : (CityGreedyFrontier l r mask cols covered factories )),
  forall (i : Z), ((((0 <= i) /\ (i < (source + 1 ))) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= (Znth source r 0)))
.

Definition city_interval_cover_entail_wit_3_1_split_goal_2 :=
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (l)) = cells)) (PreH3 : (((@Zlength Z) (r)) = cells)) (PreH4 : ((Znth source r 0) > best)) (PreH5 : ((Znth source l 0) <= covered)) (PreH6 : (source < cols)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (cols <= cells)) (PreH10 : (cells <= 250000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH12 : (CityIntervalAvailable l r cols )) (PreH13 : (0 <= covered)) (PreH14 : (covered < cols)) (PreH15 : (0 <= factories)) (PreH16 : (factories <= covered)) (PreH17 : (0 <= source)) (PreH18 : (source <= cols)) (PreH19 : (covered <= best)) (PreH20 : (best <= cols)) (PreH21 : (0 <= best_source)) (PreH22 : (best_source < cols)) (PreH23 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH24 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH25 : (CityGreedyFrontier l r mask cols covered factories )),
  ((Znth source r 0) <= cols)
.

Definition city_interval_cover_entail_wit_3_2 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source r 0) <= best)) (PreH2 : ((Znth source l 0) <= covered)) (PreH3 : (source < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cols <= cells)) (PreH7 : (cells <= 250000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH9 : (CityIntervalAvailable l r cols )) (PreH10 : (0 <= covered)) (PreH11 : (covered < cols)) (PreH12 : (0 <= factories)) (PreH13 : (factories <= covered)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (covered <= best)) (PreH17 : (best <= cols)) (PreH18 : (0 <= best_source)) (PreH19 : (best_source < cols)) (PreH20 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH21 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH22 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full right cells r )
  **  (IntArray.full left cells l )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> (source + 1 ))
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full selected cols mask )
|--
  EX (covered_2: Z)  (factories_2: Z)  (source_2: Z)  (best_2: Z)  (best_source_2: Z)  (mask_2: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered_2) ”
  &&  “ (covered_2 < cols) ”
  &&  “ (0 <= factories_2) ”
  &&  “ (factories_2 <= covered_2) ”
  &&  “ (0 <= source_2) ”
  &&  “ (source_2 <= cols) ”
  &&  “ (covered_2 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (0 <= best_source_2) ”
  &&  “ (best_source_2 < cols) ”
  &&  “ ((best_2 > covered_2) -> (((best_source_2 < source_2) /\ (((@Znth Z) (best_source_2) (l) (0)) <= covered_2)) /\ (((@Znth Z) (best_source_2) (r) (0)) = best_2))) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < source_2)) /\ (((@Znth Z) (i) (l) (0)) <= covered_2)) -> (((@Znth Z) (i) (r) (0)) <= best_2)) ”
  &&  “ (CityGreedyFrontier l r mask_2 cols covered_2 factories_2 ) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered_2)
  **  ((( &( "factories" ) )) # Int  |-> factories_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "best_source" ) )) # Int  |-> best_source_2)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask_2 )
.

Definition city_interval_cover_entail_wit_3_3 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source l 0) > covered)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cols <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH8 : (CityIntervalAvailable l r cols )) (PreH9 : (0 <= covered)) (PreH10 : (covered < cols)) (PreH11 : (0 <= factories)) (PreH12 : (factories <= covered)) (PreH13 : (0 <= source)) (PreH14 : (source <= cols)) (PreH15 : (covered <= best)) (PreH16 : (best <= cols)) (PreH17 : (0 <= best_source)) (PreH18 : (best_source < cols)) (PreH19 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH20 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH21 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full left cells l )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered)
  **  ((( &( "factories" ) )) # Int  |-> factories)
  **  ((( &( "source" ) )) # Int  |-> (source + 1 ))
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_source" ) )) # Int  |-> best_source)
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  EX (covered_2: Z)  (factories_2: Z)  (source_2: Z)  (best_2: Z)  (best_source_2: Z)  (mask_2: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered_2) ”
  &&  “ (covered_2 < cols) ”
  &&  “ (0 <= factories_2) ”
  &&  “ (factories_2 <= covered_2) ”
  &&  “ (0 <= source_2) ”
  &&  “ (source_2 <= cols) ”
  &&  “ (covered_2 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (0 <= best_source_2) ”
  &&  “ (best_source_2 < cols) ”
  &&  “ ((best_2 > covered_2) -> (((best_source_2 < source_2) /\ (((@Znth Z) (best_source_2) (l) (0)) <= covered_2)) /\ (((@Znth Z) (best_source_2) (r) (0)) = best_2))) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < source_2)) /\ (((@Znth Z) (i) (l) (0)) <= covered_2)) -> (((@Znth Z) (i) (r) (0)) <= best_2)) ”
  &&  “ (CityGreedyFrontier l r mask_2 cols covered_2 factories_2 ) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered_2)
  **  ((( &( "factories" ) )) # Int  |-> factories_2)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "best_source" ) )) # Int  |-> best_source_2)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask_2 )
.

Definition city_interval_cover_entail_wit_4 :=
(
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered < cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (0 <= source)) (PreH13 : (source <= cols)) (PreH14 : (covered <= best)) (PreH15 : (best <= cols)) (PreH16 : (0 <= best_source)) (PreH17 : (best_source < cols)) (PreH18 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH19 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH20 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full selected cols ((@replace_Znth Z) (best_source) (1) (mask)) )
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> best)
  **  ((( &( "factories" ) )) # Int  |-> (factories + 1 ))
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
|--
  EX (covered_2: Z)  (factories_2: Z)  (mask_2: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered_2) ”
  &&  “ (covered_2 <= cols) ”
  &&  “ (0 <= factories_2) ”
  &&  “ (factories_2 <= covered_2) ”
  &&  “ (CityGreedyFrontier l r mask_2 cols covered_2 factories_2 ) ”
  &&  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "cells" ) )) # Int  |-> cells)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "covered" ) )) # Int  |-> covered_2)
  **  ((( &( "factories" ) )) # Int  |-> factories_2)
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask_2 )
) \/
(
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (r)) = cells)) (PreH2 : (((@Zlength Z) (l)) = cells)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (best_source) (1) (mask)))) = cols)) (PreH4 : (source >= cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )) (PreH11 : (0 <= covered)) (PreH12 : (covered < cols)) (PreH13 : (0 <= factories)) (PreH14 : (factories <= covered)) (PreH15 : (0 <= source)) (PreH16 : (source <= cols)) (PreH17 : (covered <= best)) (PreH18 : (best <= cols)) (PreH19 : (0 <= best_source)) (PreH20 : (best_source < cols)) (PreH21 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH22 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH23 : (CityGreedyFrontier l r mask cols covered factories )),
  TT && emp 
|--
  “ (CityGreedyFrontier l r ((@replace_Znth Z) (best_source) (1) (mask)) cols best (factories + 1 ) ) ”
  &&  “ ((factories + 1 ) <= best) ”
  &&  emp
).

Definition city_interval_cover_entail_wit_4_split_goal_1 :=
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (r)) = cells)) (PreH2 : (((@Zlength Z) (l)) = cells)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (best_source) (1) (mask)))) = cols)) (PreH4 : (source >= cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )) (PreH11 : (0 <= covered)) (PreH12 : (covered < cols)) (PreH13 : (0 <= factories)) (PreH14 : (factories <= covered)) (PreH15 : (0 <= source)) (PreH16 : (source <= cols)) (PreH17 : (covered <= best)) (PreH18 : (best <= cols)) (PreH19 : (0 <= best_source)) (PreH20 : (best_source < cols)) (PreH21 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH22 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH23 : (CityGreedyFrontier l r mask cols covered factories )),
  (CityGreedyFrontier l r ((@replace_Znth Z) (best_source) (1) (mask)) cols best (factories + 1 ) )
.

Definition city_interval_cover_entail_wit_4_split_goal_2 :=
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (r)) = cells)) (PreH2 : (((@Zlength Z) (l)) = cells)) (PreH3 : (((@Zlength Z) (((@replace_Znth Z) (best_source) (1) (mask)))) = cols)) (PreH4 : (source >= cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )) (PreH11 : (0 <= covered)) (PreH12 : (covered < cols)) (PreH13 : (0 <= factories)) (PreH14 : (factories <= covered)) (PreH15 : (0 <= source)) (PreH16 : (source <= cols)) (PreH17 : (covered <= best)) (PreH18 : (best <= cols)) (PreH19 : (0 <= best_source)) (PreH20 : (best_source < cols)) (PreH21 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH22 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH23 : (CityGreedyFrontier l r mask cols covered factories )),
  ((factories + 1 ) <= best)
.

Definition city_interval_cover_return_wit_1 :=
(
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (mask: (@list Z))  (PreH1 : (covered >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered <= cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  EX (mask_2: (@list Z)) ,
  “ (1 <= factories) ”
  &&  “ (factories <= cols) ”
  &&  “ (CityIntervalSolution l r mask_2 cols factories ) ”
  &&  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask_2 )
) \/
(
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (r)) = cells)) (PreH3 : (((@Zlength Z) (l)) = cells)) (PreH4 : (covered >= cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )) (PreH11 : (0 <= covered)) (PreH12 : (covered <= cols)) (PreH13 : (0 <= factories)) (PreH14 : (factories <= covered)) (PreH15 : (CityGreedyFrontier l r mask cols covered factories )),
  TT && emp 
|--
  “ (CityIntervalSolution l r mask cols factories ) ”
  &&  “ (1 <= factories) ”
  &&  emp
).

Definition city_interval_cover_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (r)) = cells)) (PreH3 : (((@Zlength Z) (l)) = cells)) (PreH4 : (covered >= cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )) (PreH11 : (0 <= covered)) (PreH12 : (covered <= cols)) (PreH13 : (0 <= factories)) (PreH14 : (factories <= covered)) (PreH15 : (CityGreedyFrontier l r mask cols covered factories )),
  (CityIntervalSolution l r mask cols factories )
.

Definition city_interval_cover_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (r: (@list Z)) (cells: Z) (cols: Z) (covered: Z) (factories: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (((@Zlength Z) (r)) = cells)) (PreH3 : (((@Zlength Z) (l)) = cells)) (PreH4 : (covered >= cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (cols <= cells)) (PreH8 : (cells <= 250000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH10 : (CityIntervalAvailable l r cols )) (PreH11 : (0 <= covered)) (PreH12 : (covered <= cols)) (PreH13 : (0 <= factories)) (PreH14 : (factories <= covered)) (PreH15 : (CityGreedyFrontier l r mask cols covered factories )),
  (1 <= factories)
.

Definition city_interval_cover_partial_solve_wit_1 :=
forall (l: (@list Z)) (r: (@list Z)) (old: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z)  (PreH1 : (1 <= cols)) (PreH2 : (cols <= 500)) (PreH3 : (cols <= cells)) (PreH4 : (cells <= 250000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH6 : (CityIntervalAvailable l r cols )),
  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols old )
|--
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  (IntArray.full selected cols old )
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
.

Definition city_interval_cover_partial_solve_wit_2 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered < cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (0 <= source)) (PreH13 : (source <= cols)) (PreH14 : (covered <= best)) (PreH15 : (best <= cols)) (PreH16 : (0 <= best_source)) (PreH17 : (best_source < cols)) (PreH18 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH19 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH20 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  “ (source < cols) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered < cols) ”
  &&  “ (0 <= factories) ”
  &&  “ (factories <= covered) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (covered <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (0 <= best_source) ”
  &&  “ (best_source < cols) ”
  &&  “ ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best))) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best)) ”
  &&  “ (CityGreedyFrontier l r mask cols covered factories ) ”
  &&  (((left + (source * sizeof(INT)))) # Int  |-> (Znth source l 0))
  **  (IntArray.missing_i left source 0 cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
.

Definition city_interval_cover_partial_solve_wit_3 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source l 0) <= covered)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (cols <= cells)) (PreH6 : (cells <= 250000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH8 : (CityIntervalAvailable l r cols )) (PreH9 : (0 <= covered)) (PreH10 : (covered < cols)) (PreH11 : (0 <= factories)) (PreH12 : (factories <= covered)) (PreH13 : (0 <= source)) (PreH14 : (source <= cols)) (PreH15 : (covered <= best)) (PreH16 : (best <= cols)) (PreH17 : (0 <= best_source)) (PreH18 : (best_source < cols)) (PreH19 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH20 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH21 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  “ ((Znth source l 0) <= covered) ”
  &&  “ (source < cols) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered < cols) ”
  &&  “ (0 <= factories) ”
  &&  “ (factories <= covered) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (covered <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (0 <= best_source) ”
  &&  “ (best_source < cols) ”
  &&  “ ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best))) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best)) ”
  &&  “ (CityGreedyFrontier l r mask cols covered factories ) ”
  &&  (((right + (source * sizeof(INT)))) # Int  |-> (Znth source r 0))
  **  (IntArray.missing_i right source 0 cells r )
  **  (IntArray.full left cells l )
  **  (IntArray.full selected cols mask )
.

Definition city_interval_cover_partial_solve_wit_4 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : ((Znth source r 0) > best)) (PreH2 : ((Znth source l 0) <= covered)) (PreH3 : (source < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (cols <= cells)) (PreH7 : (cells <= 250000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH9 : (CityIntervalAvailable l r cols )) (PreH10 : (0 <= covered)) (PreH11 : (covered < cols)) (PreH12 : (0 <= factories)) (PreH13 : (factories <= covered)) (PreH14 : (0 <= source)) (PreH15 : (source <= cols)) (PreH16 : (covered <= best)) (PreH17 : (best <= cols)) (PreH18 : (0 <= best_source)) (PreH19 : (best_source < cols)) (PreH20 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH21 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH22 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full right cells r )
  **  (IntArray.full left cells l )
  **  (IntArray.full selected cols mask )
|--
  “ ((Znth source r 0) > best) ”
  &&  “ ((Znth source l 0) <= covered) ”
  &&  “ (source < cols) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered < cols) ”
  &&  “ (0 <= factories) ”
  &&  “ (factories <= covered) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (covered <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (0 <= best_source) ”
  &&  “ (best_source < cols) ”
  &&  “ ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best))) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best)) ”
  &&  “ (CityGreedyFrontier l r mask cols covered factories ) ”
  &&  (((right + (source * sizeof(INT)))) # Int  |-> (Znth source r 0))
  **  (IntArray.missing_i right source 0 cells r )
  **  (IntArray.full left cells l )
  **  (IntArray.full selected cols mask )
.

Definition city_interval_cover_partial_solve_wit_5 :=
forall (l: (@list Z)) (r: (@list Z)) (left: Z) (right: Z) (cells: Z) (cols: Z) (selected: Z) (covered: Z) (factories: Z) (source: Z) (best: Z) (best_source: Z) (mask: (@list Z))  (PreH1 : (source >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (cols <= cells)) (PreH5 : (cells <= 250000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols)))) (PreH7 : (CityIntervalAvailable l r cols )) (PreH8 : (0 <= covered)) (PreH9 : (covered < cols)) (PreH10 : (0 <= factories)) (PreH11 : (factories <= covered)) (PreH12 : (0 <= source)) (PreH13 : (source <= cols)) (PreH14 : (covered <= best)) (PreH15 : (best <= cols)) (PreH16 : (0 <= best_source)) (PreH17 : (best_source < cols)) (PreH18 : ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best)))) (PreH19 : forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best))) (PreH20 : (CityGreedyFrontier l r mask cols covered factories )),
  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
  **  (IntArray.full selected cols mask )
|--
  “ (source >= cols) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= cells) ”
  &&  “ (cells <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (0 <= covered) ”
  &&  “ (covered < cols) ”
  &&  “ (0 <= factories) ”
  &&  “ (factories <= covered) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (covered <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (0 <= best_source) ”
  &&  “ (best_source < cols) ”
  &&  “ ((best > covered) -> (((best_source < source) /\ (((@Znth Z) (best_source) (l) (0)) <= covered)) /\ (((@Znth Z) (best_source) (r) (0)) = best))) ”
  &&  “ forall (i : Z), ((((0 <= i) /\ (i < source)) /\ (((@Znth Z) (i) (l) (0)) <= covered)) -> (((@Znth Z) (i) (r) (0)) <= best)) ”
  &&  “ (CityGreedyFrontier l r mask cols covered factories ) ”
  &&  (((selected + (best_source * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i selected best_source 0 cols mask )
  **  (IntArray.full left cells l )
  **  (IntArray.full right cells r )
.

(*----- Function city_count_selected -----*)

Definition city_count_selected_safety_wit_1 :=
forall (mask: (@list Z)) (selected: Z) (cols: Z)  (PreH1 : (1 <= cols)) (PreH2 : (cols <= 500)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  (IntArray.full selected cols mask )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_count_selected_safety_wit_2 :=
forall (mask: (@list Z)) (selected: Z) (cols: Z)  (PreH1 : (1 <= cols)) (PreH2 : (cols <= 500)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((( &( "source" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  (IntArray.full selected cols mask )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_count_selected_safety_wit_3 :=
(
forall (mask: (@list Z)) (selected: Z) (cols: Z) (source: Z) (count: Z)  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= source)) (PreH5 : (source <= cols)) (PreH6 : (0 <= count)) (PreH7 : (count <= source)) (PreH8 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + (Znth source mask 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + (Znth source mask 0) )) ”
) \/
(
forall (mask: (@list Z)) (selected: Z) (cols: Z) (source: Z) (count: Z)  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= source)) (PreH5 : (source <= cols)) (PreH6 : (0 <= count)) (PreH7 : (count <= source)) (PreH8 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + (Znth source mask 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (count + (Znth source mask 0) )) ”
).

Definition city_count_selected_safety_wit_3_split_goal_1 :=
forall (mask: (@list Z)) (selected: Z) (cols: Z) (source: Z) (count: Z)  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= source)) (PreH5 : (source <= cols)) (PreH6 : (0 <= count)) (PreH7 : (count <= source)) (PreH8 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + (Znth source mask 0) ) <= INT_MAX) ”
.

Definition city_count_selected_safety_wit_3_split_goal_2 :=
forall (mask: (@list Z)) (selected: Z) (cols: Z) (source: Z) (count: Z)  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= source)) (PreH5 : (source <= cols)) (PreH6 : (0 <= count)) (PreH7 : (count <= source)) (PreH8 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((INT_MIN) <= (count + (Znth source mask 0) )) ”
.

Definition city_count_selected_safety_wit_4 :=
forall (mask: (@list Z)) (selected: Z) (cols: Z) (source: Z) (count: Z)  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= source)) (PreH5 : (source <= cols)) (PreH6 : (0 <= count)) (PreH7 : (count <= source)) (PreH8 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "count" ) )) # Int  |-> (count + (Znth source mask 0) ))
|--
  “ ((source + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (source + 1 )) ”
.

Definition city_count_selected_safety_wit_5 :=
forall (mask: (@list Z)) (selected: Z) (cols: Z) (source: Z) (count: Z)  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= source)) (PreH5 : (source <= cols)) (PreH6 : (0 <= count)) (PreH7 : (count <= source)) (PreH8 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "count" ) )) # Int  |-> (count + (Znth source mask 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_count_selected_entail_wit_1 :=
(
forall (mask: (@list Z)) (selected: Z) (cols: Z)  (PreH1 : (1 <= cols)) (PreH2 : (cols <= 500)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((( &( "source" ) )) # Int  |-> 0)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  (IntArray.full selected cols mask )
|--
  EX (source: Z)  (count: Z) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= source) ”
  &&  “ (count = (sum (((@sublist Z) (0) (source) (mask))))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full selected cols mask )
) \/
(
forall (mask: (@list Z)) (cols: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  TT && emp 
|--
  “ ((sum (((@sublist Z) (0) (0) (mask)))) <= 0) ”
  &&  “ (0 <= (sum (((@sublist Z) (0) (0) (mask))))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (mask))))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (mask))))) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (mask))))) ”
  &&  emp
).

Definition city_count_selected_entail_wit_1_split_goal_1 :=
forall (mask: (@list Z)) (cols: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((sum (((@sublist Z) (0) (0) (mask)))) <= 0)
.

Definition city_count_selected_entail_wit_1_split_goal_2 :=
forall (mask: (@list Z)) (cols: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (0 <= (sum (((@sublist Z) (0) (0) (mask)))))
.

Definition city_count_selected_entail_wit_1_split_goal_3 :=
forall (mask: (@list Z)) (cols: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (0 = (sum (((@sublist Z) (0) (0) (mask)))))
.

Definition city_count_selected_entail_wit_1_split_goal_4 :=
forall (mask: (@list Z)) (cols: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (0 = (sum (((@sublist Z) (0) (0) (mask)))))
.

Definition city_count_selected_entail_wit_1_split_goal_5 :=
forall (mask: (@list Z)) (cols: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (0 = (sum (((@sublist Z) (0) (0) (mask)))))
.

Definition city_count_selected_entail_wit_2 :=
(
forall (mask: (@list Z)) (selected: Z) (cols: Z) (source: Z) (count: Z)  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= source)) (PreH5 : (source <= cols)) (PreH6 : (0 <= count)) (PreH7 : (count <= source)) (PreH8 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Int  |-> (source + 1 ))
  **  ((( &( "count" ) )) # Int  |-> (count + (Znth source mask 0) ))
|--
  EX (source_2: Z)  (count_2: Z) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= source_2) ”
  &&  “ (source_2 <= cols) ”
  &&  “ (0 <= count_2) ”
  &&  “ (count_2 <= source_2) ”
  &&  “ (count_2 = (sum (((@sublist Z) (0) (source_2) (mask))))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "source" ) )) # Int  |-> source_2)
  **  ((( &( "count" ) )) # Int  |-> count_2)
  **  (IntArray.full selected cols mask )
) \/
(
forall (mask: (@list Z)) (cols: Z) (source: Z) (count: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= source)) (PreH6 : (source <= cols)) (PreH7 : (0 <= count)) (PreH8 : (count <= source)) (PreH9 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  TT && emp 
|--
  “ ((sum (((@sublist Z) (0) ((source + 1 )) (mask)))) <= (source + 1 )) ”
  &&  “ (0 <= (sum (((@sublist Z) (0) ((source + 1 )) (mask))))) ”
  &&  “ ((count + (Znth source mask 0) ) = (sum (((@sublist Z) (0) ((source + 1 )) (mask))))) ”
  &&  “ ((count + (Znth source mask 0) ) = (sum (((@sublist Z) (0) ((source + 1 )) (mask))))) ”
  &&  “ ((count + (Znth source mask 0) ) = (sum (((@sublist Z) (0) ((source + 1 )) (mask))))) ”
  &&  emp
).

Definition city_count_selected_entail_wit_2_split_goal_1 :=
forall (mask: (@list Z)) (cols: Z) (source: Z) (count: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= source)) (PreH6 : (source <= cols)) (PreH7 : (0 <= count)) (PreH8 : (count <= source)) (PreH9 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((sum (((@sublist Z) (0) ((source + 1 )) (mask)))) <= (source + 1 ))
.

Definition city_count_selected_entail_wit_2_split_goal_2 :=
forall (mask: (@list Z)) (cols: Z) (source: Z) (count: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= source)) (PreH6 : (source <= cols)) (PreH7 : (0 <= count)) (PreH8 : (count <= source)) (PreH9 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (0 <= (sum (((@sublist Z) (0) ((source + 1 )) (mask)))))
.

Definition city_count_selected_entail_wit_2_split_goal_3 :=
forall (mask: (@list Z)) (cols: Z) (source: Z) (count: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= source)) (PreH6 : (source <= cols)) (PreH7 : (0 <= count)) (PreH8 : (count <= source)) (PreH9 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((count + (Znth source mask 0) ) = (sum (((@sublist Z) (0) ((source + 1 )) (mask)))))
.

Definition city_count_selected_entail_wit_2_split_goal_4 :=
forall (mask: (@list Z)) (cols: Z) (source: Z) (count: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= source)) (PreH6 : (source <= cols)) (PreH7 : (0 <= count)) (PreH8 : (count <= source)) (PreH9 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((count + (Znth source mask 0) ) = (sum (((@sublist Z) (0) ((source + 1 )) (mask)))))
.

Definition city_count_selected_entail_wit_2_split_goal_5 :=
forall (mask: (@list Z)) (cols: Z) (source: Z) (count: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (source < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= source)) (PreH6 : (source <= cols)) (PreH7 : (0 <= count)) (PreH8 : (count <= source)) (PreH9 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  ((count + (Znth source mask 0) ) = (sum (((@sublist Z) (0) ((source + 1 )) (mask)))))
.

Definition city_count_selected_return_wit_1 :=
(
forall (mask: (@list Z)) (selected: Z) (cols: Z) (source: Z) (count: Z)  (PreH1 : (source >= cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= source)) (PreH5 : (source <= cols)) (PreH6 : (0 <= count)) (PreH7 : (count <= source)) (PreH8 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (IntArray.full selected cols mask )
|--
  “ (count = (sum (mask))) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= cols) ”
  &&  (IntArray.full selected cols mask )
) \/
(
forall (mask: (@list Z)) (cols: Z) (source: Z) (count: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (source >= cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= source)) (PreH6 : (source <= cols)) (PreH7 : (0 <= count)) (PreH8 : (count <= source)) (PreH9 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  TT && emp 
|--
  “ (count = (sum (mask))) ”
  &&  emp
).

Definition city_count_selected_return_wit_1_split_goal_1 :=
forall (mask: (@list Z)) (cols: Z) (source: Z) (count: Z)  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (source >= cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= source)) (PreH6 : (source <= cols)) (PreH7 : (0 <= count)) (PreH8 : (count <= source)) (PreH9 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (count = (sum (mask)))
.

Definition city_count_selected_partial_solve_wit_1 :=
forall (mask: (@list Z)) (selected: Z) (cols: Z) (source: Z) (count: Z)  (PreH1 : (source < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= source)) (PreH5 : (source <= cols)) (PreH6 : (0 <= count)) (PreH7 : (count <= source)) (PreH8 : (count = (sum (((@sublist Z) (0) (source) (mask)))))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))),
  (IntArray.full selected cols mask )
|--
  “ (source < cols) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= cols) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= source) ”
  &&  “ (count = (sum (((@sublist Z) (0) (source) (mask))))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  (((selected + (source * sizeof(INT)))) # Int  |-> (Znth source mask 0))
  **  (IntArray.missing_i selected source 0 cols mask )
.

(*----- Function city_next_selection -----*)

Definition city_next_selection_safety_wit_1 :=
forall (old: (@list Z)) (selected: Z) (cols: Z)  (PreH1 : (1 <= cols)) (PreH2 : (cols <= 500)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (old) (0)) = 0) \/ (((@Znth Z) (i) (old) (0)) = 1)))),
  ((( &( "position" ) )) # Int  |->_)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  (IntArray.full selected cols old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_next_selection_safety_wit_2 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= position)) (PreH5 : (position <= cols)) (PreH6 : (((@Zlength Z) (old)) = cols)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH9 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_next_selection_safety_wit_3 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : ((Znth position mask 0) <> 0)) (PreH2 : (position < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= position)) (PreH6 : (position <= cols)) (PreH7 : (((@Zlength Z) (old)) = cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH10 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_next_selection_safety_wit_4 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : ((Znth position mask 0) <> 0)) (PreH2 : (position < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= position)) (PreH6 : (position <= cols)) (PreH7 : (((@Zlength Z) (old)) = cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH10 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols ((@replace_Znth Z) (position) (0) (mask)) )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
|--
  “ ((position + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (position + 1 )) ”
.

Definition city_next_selection_safety_wit_5 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : ((Znth position mask 0) <> 0)) (PreH2 : (position < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= position)) (PreH6 : (position <= cols)) (PreH7 : (((@Zlength Z) (old)) = cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH10 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols ((@replace_Znth Z) (position) (0) (mask)) )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_next_selection_safety_wit_6 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position <> cols)) (PreH2 : (position >= cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= position)) (PreH6 : (position <= cols)) (PreH7 : (((@Zlength Z) (old)) = cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH10 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full selected cols mask )
|--
  “ False ”
.

Definition city_next_selection_safety_wit_7 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position = cols)) (PreH2 : ((Znth position mask 0) = 0)) (PreH3 : (position < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
|--
  “ False ”
.

Definition city_next_selection_safety_wit_8 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position = cols)) (PreH2 : (position >= cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= position)) (PreH6 : (position <= cols)) (PreH7 : (((@Zlength Z) (old)) = cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH10 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full selected cols mask )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_next_selection_safety_wit_9 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position <> cols)) (PreH2 : ((Znth position mask 0) = 0)) (PreH3 : (position < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols mask )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_next_selection_safety_wit_10 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position <> cols)) (PreH2 : ((Znth position mask 0) = 0)) (PreH3 : (position < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols ((@replace_Znth Z) (position) (1) (mask)) )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_next_selection_entail_wit_1 :=
(
forall (old: (@list Z)) (selected: Z) (cols: Z)  (PreH1 : (1 <= cols)) (PreH2 : (cols <= 500)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (old) (0)) = 0) \/ (((@Znth Z) (i) (old) (0)) = 1)))),
  ((( &( "position" ) )) # Int  |-> 0)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  (IntArray.full selected cols old )
|--
  EX (position: Z)  (mask: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= cols) ”
  &&  “ (((@Zlength Z) (old)) = cols) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0))) ”
  &&  “ forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0)))) ”
  &&  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position)
  **  (IntArray.full selected cols mask )
) \/
(
forall (old: (@list Z)) (cols: Z)  (PreH1 : (((@Zlength Z) (old)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (old) (0)) = 0) \/ (((@Znth Z) (i) (old) (0)) = 1)))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (old) (0)) = ((@Znth Z) (i) (old) (0)))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (old) (0)) = 0))) ”
  &&  emp
).

Definition city_next_selection_entail_wit_1_split_goal_1 :=
forall (old: (@list Z)) (cols: Z)  (PreH1 : (((@Zlength Z) (old)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (old) (0)) = 0) \/ (((@Znth Z) (i) (old) (0)) = 1)))),
  forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (old) (0)) = ((@Znth Z) (i) (old) (0))))
.

Definition city_next_selection_entail_wit_1_split_goal_2 :=
forall (old: (@list Z)) (cols: Z)  (PreH1 : (((@Zlength Z) (old)) = cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (old) (0)) = 0) \/ (((@Znth Z) (i) (old) (0)) = 1)))),
  forall (i : Z), (((0 <= i) /\ (i < 0)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (old) (0)) = 0)))
.

Definition city_next_selection_entail_wit_2 :=
(
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : ((Znth position mask 0) <> 0)) (PreH2 : (position < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= position)) (PreH6 : (position <= cols)) (PreH7 : (((@Zlength Z) (old)) = cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH10 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols ((@replace_Znth Z) (position) (0) (mask)) )
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> (position + 1 ))
|--
  EX (position_2: Z)  (mask_2: (@list Z)) ,
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= position_2) ”
  &&  “ (position_2 <= cols) ”
  &&  “ (((@Zlength Z) (old)) = cols) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < position_2)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask_2) (0)) = 0))) ”
  &&  “ forall (i : Z), (((position_2 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask_2) (0)) = ((@Znth Z) (i) (old) (0)))) ”
  &&  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "position" ) )) # Int  |-> position_2)
  **  (IntArray.full selected cols mask_2 )
) \/
(
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (position) (0) (mask)))) = cols)) (PreH2 : ((Znth position mask 0) <> 0)) (PreH3 : (position < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  TT && emp 
|--
  “ forall (i : Z), ((((position + 1 ) <= i) /\ (i < cols)) -> (((@Znth Z) (i) (((@replace_Znth Z) (position) (0) (mask))) (0)) = ((@Znth Z) (i) (old) (0)))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (position + 1 ))) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (((@replace_Znth Z) (position) (0) (mask))) (0)) = 0))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (((@replace_Znth Z) (position) (0) (mask))) (0)) = 0) \/ (((@Znth Z) (i) (((@replace_Znth Z) (position) (0) (mask))) (0)) = 1))) ”
  &&  emp
).

Definition city_next_selection_entail_wit_2_split_goal_1 :=
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (position) (0) (mask)))) = cols)) (PreH2 : ((Znth position mask 0) <> 0)) (PreH3 : (position < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  forall (i : Z), ((((position + 1 ) <= i) /\ (i < cols)) -> (((@Znth Z) (i) (((@replace_Znth Z) (position) (0) (mask))) (0)) = ((@Znth Z) (i) (old) (0))))
.

Definition city_next_selection_entail_wit_2_split_goal_2 :=
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (position) (0) (mask)))) = cols)) (PreH2 : ((Znth position mask 0) <> 0)) (PreH3 : (position < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  forall (i : Z), (((0 <= i) /\ (i < (position + 1 ))) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (((@replace_Znth Z) (position) (0) (mask))) (0)) = 0)))
.

Definition city_next_selection_entail_wit_2_split_goal_3 :=
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (position) (0) (mask)))) = cols)) (PreH2 : ((Znth position mask 0) <> 0)) (PreH3 : (position < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (((@replace_Znth Z) (position) (0) (mask))) (0)) = 0) \/ (((@Znth Z) (i) (((@replace_Znth Z) (position) (0) (mask))) (0)) = 1)))
.

Definition city_next_selection_return_wit_1 :=
(
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position <> cols)) (PreH2 : ((Znth position mask 0) = 0)) (PreH3 : (position < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols ((@replace_Znth Z) (position) (1) (mask)) )
|--
  EX (mask_2: (@list Z)) ,
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
  &&  “ (1 = 1) ”
  &&  “ ((CityMaskRank (mask_2)) = ((CityMaskRank (old)) + 1 )) ”
  &&  (IntArray.full selected cols mask_2 )
) \/
(
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (position) (1) (mask)))) = cols)) (PreH2 : (position <> cols)) (PreH3 : ((Znth position mask 0) = 0)) (PreH4 : (position < cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= position)) (PreH8 : (position <= cols)) (PreH9 : (((@Zlength Z) (old)) = cols)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH12 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  TT && emp 
|--
  “ ((CityMaskRank (((@replace_Znth Z) (position) (1) (mask)))) = ((CityMaskRank (old)) + 1 )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (((@replace_Znth Z) (position) (1) (mask))) (0)) = 0) \/ (((@Znth Z) (i) (((@replace_Znth Z) (position) (1) (mask))) (0)) = 1))) ”
  &&  emp
).

Definition city_next_selection_return_wit_1_split_goal_1 :=
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (position) (1) (mask)))) = cols)) (PreH2 : (position <> cols)) (PreH3 : ((Znth position mask 0) = 0)) (PreH4 : (position < cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= position)) (PreH8 : (position <= cols)) (PreH9 : (((@Zlength Z) (old)) = cols)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH12 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  ((CityMaskRank (((@replace_Znth Z) (position) (1) (mask)))) = ((CityMaskRank (old)) + 1 ))
.

Definition city_next_selection_return_wit_1_split_goal_2 :=
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (position) (1) (mask)))) = cols)) (PreH2 : (position <> cols)) (PreH3 : ((Znth position mask 0) = 0)) (PreH4 : (position < cols)) (PreH5 : (1 <= cols)) (PreH6 : (cols <= 500)) (PreH7 : (0 <= position)) (PreH8 : (position <= cols)) (PreH9 : (((@Zlength Z) (old)) = cols)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH12 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (((@replace_Znth Z) (position) (1) (mask))) (0)) = 0) \/ (((@Znth Z) (i) (((@replace_Znth Z) (position) (1) (mask))) (0)) = 1)))
.

Definition city_next_selection_return_wit_2 :=
(
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position = cols)) (PreH2 : (position >= cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= position)) (PreH6 : (position <= cols)) (PreH7 : (((@Zlength Z) (old)) = cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH10 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols mask )
|--
  EX (mask_2: (@list Z)) ,
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
  &&  “ (0 = 0) ”
  &&  “ ((CityMaskRank (old)) = ((CityMaskLimit (cols)) - 1 )) ”
  &&  “ ((CityMaskRank (mask_2)) = 0) ”
  &&  (IntArray.full selected cols mask_2 )
) \/
(
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (position = cols)) (PreH3 : (position >= cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  TT && emp 
|--
  “ ((CityMaskRank (mask)) = 0) ”
  &&  “ ((CityMaskRank (old)) = ((CityMaskLimit (cols)) - 1 )) ”
  &&  emp
).

Definition city_next_selection_return_wit_2_split_goal_1 :=
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (position = cols)) (PreH3 : (position >= cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  ((CityMaskRank (mask)) = 0)
.

Definition city_next_selection_return_wit_2_split_goal_2 :=
forall (old: (@list Z)) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (((@Zlength Z) (mask)) = cols)) (PreH2 : (position = cols)) (PreH3 : (position >= cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  ((CityMaskRank (old)) = ((CityMaskLimit (cols)) - 1 ))
.

Definition city_next_selection_partial_solve_wit_1 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position < cols)) (PreH2 : (1 <= cols)) (PreH3 : (cols <= 500)) (PreH4 : (0 <= position)) (PreH5 : (position <= cols)) (PreH6 : (((@Zlength Z) (old)) = cols)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH9 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols mask )
|--
  “ (position < cols) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= cols) ”
  &&  “ (((@Zlength Z) (old)) = cols) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0))) ”
  &&  “ forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0)))) ”
  &&  (((selected + (position * sizeof(INT)))) # Int  |-> (Znth position mask 0))
  **  (IntArray.missing_i selected position 0 cols mask )
.

Definition city_next_selection_partial_solve_wit_2 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : ((Znth position mask 0) <> 0)) (PreH2 : (position < cols)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (0 <= position)) (PreH6 : (position <= cols)) (PreH7 : (((@Zlength Z) (old)) = cols)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH10 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols mask )
|--
  “ ((Znth position mask 0) <> 0) ”
  &&  “ (position < cols) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= cols) ”
  &&  “ (((@Zlength Z) (old)) = cols) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0))) ”
  &&  “ forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0)))) ”
  &&  (((selected + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i selected position 0 cols mask )
.

Definition city_next_selection_partial_solve_wit_3 :=
forall (old: (@list Z)) (selected: Z) (cols: Z) (position: Z) (mask: (@list Z))  (PreH1 : (position <> cols)) (PreH2 : ((Znth position mask 0) = 0)) (PreH3 : (position < cols)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (0 <= position)) (PreH7 : (position <= cols)) (PreH8 : (((@Zlength Z) (old)) = cols)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0)))) (PreH11 : forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0))))),
  (IntArray.full selected cols mask )
|--
  “ (position <> cols) ”
  &&  “ ((Znth position mask 0) = 0) ”
  &&  “ (position < cols) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= position) ”
  &&  “ (position <= cols) ”
  &&  “ (((@Zlength Z) (old)) = cols) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < position)) -> ((((@Znth Z) (i) (old) (0)) = 1) /\ (((@Znth Z) (i) (mask) (0)) = 0))) ”
  &&  “ forall (i : Z), (((position <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = ((@Znth Z) (i) (old) (0)))) ”
  &&  (((selected + (position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i selected position 0 cols mask )
.

(*----- Function city_exhaustive -----*)

Definition city_exhaustive_safety_wit_1 :=
forall (h: (@list Z)) (mask0: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : ((CityAllMissing (h) (rows) (cols)) = 0)),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask0 )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_exhaustive_safety_wit_2 :=
forall (h: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (mask: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 0))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : ((CityAllMissing (h) (rows) (cols)) = 0)),
  ((( &( "more" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> cols)
  **  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition city_exhaustive_safety_wit_3 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z))  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH6 : (1 <= best)) (PreH7 : (best <= cols)) (PreH8 : (more = 0)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH11 : ((more = 0) -> (CityMinimum h rows cols best ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_exhaustive_safety_wit_4 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z))  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH6 : (1 <= best)) (PreH7 : (best <= cols)) (PreH8 : (more = 1)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH10 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH11 : ((more = 0) -> (CityMinimum h rows cols best ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_exhaustive_safety_wit_5 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z))  (PreH1 : (more <> 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH7 : (1 <= best)) (PreH8 : (best <= cols)) (PreH9 : (more = 0)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH11 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH12 : ((more = 0) -> (CityMinimum h rows cols best ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ False ”
.

Definition city_exhaustive_safety_wit_6 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z))  (PreH1 : (more = 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH7 : (1 <= best)) (PreH8 : (best <= cols)) (PreH9 : (more = 1)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH11 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH12 : ((more = 0) -> (CityMinimum h rows cols best ))),
  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ False ”
.

Definition city_exhaustive_safety_wit_7 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (retval: Z) (retval_2: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= cols)) (PreH3 : (CityFloodResult h mask s rows cols cols retval_2 )) (PreH4 : (retval < best)) (PreH5 : (retval = (sum (mask)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= cols)) (PreH8 : (more <> 0)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH14 : (1 <= best)) (PreH15 : (best <= cols)) (PreH16 : (more = 1)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH19 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval_2)
  **  ((( &( "count" ) )) # Int  |-> retval)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> more)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition city_exhaustive_entail_wit_1 :=
forall (h: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (mask: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 0))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : ((CityAllMissing (h) (rows) (cols)) = 0)),
  ((( &( "more" ) )) # Int  |-> 1)
  **  ((( &( "best" ) )) # Int  |-> cols)
  **  (IntArray.full selected cols mask )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  (EX (best: Z)  (more: Z)  (mask_2: (@list Z))  (s: (@list Z))  (q: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (more = 0) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
  &&  “ ((more = 1) -> (CityEnumerationBest h mask_2 rows cols best )) ”
  &&  “ ((more = 0) -> (CityMinimum h rows cols best )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> more)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q ))
  ||
  (EX (best_2: Z)  (more_2: Z)  (mask_2: (@list Z))  (s: (@list Z))  (q: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (more_2 = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
  &&  “ ((more_2 = 1) -> (CityEnumerationBest h mask_2 rows cols best_2 )) ”
  &&  “ ((more_2 = 0) -> (CityMinimum h rows cols best_2 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q ))
.

Definition city_exhaustive_entail_wit_2_1 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (retval: Z) (retval_2: Z) (s: (@list Z)) (q: (@list Z)) (retval_3: Z) (mask_2: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1)))) (PreH2 : (retval_3 = 1)) (PreH3 : ((CityMaskRank (mask_2)) = ((CityMaskRank (mask)) + 1 ))) (PreH4 : (retval_2 = 0)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= cols)) (PreH7 : (CityFloodResult h mask s rows cols cols retval_2 )) (PreH8 : (retval < best)) (PreH9 : (retval = (sum (mask)))) (PreH10 : (0 <= retval)) (PreH11 : (retval <= cols)) (PreH12 : (more <> 0)) (PreH13 : (1 <= rows)) (PreH14 : (rows <= 500)) (PreH15 : (1 <= cols)) (PreH16 : (cols <= 500)) (PreH17 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH18 : (1 <= best)) (PreH19 : (best <= cols)) (PreH20 : (more = 1)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH23 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full selected cols mask_2 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "more" ) )) # Int  |-> retval_3)
|--
  (EX (best_2: Z)  (more_2: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (more_2 = 0) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_2 = 1) -> (CityEnumerationBest h mask_3 rows cols best_2 )) ”
  &&  “ ((more_2 = 0) -> (CityMinimum h rows cols best_2 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
  ||
  (EX (best_3: Z)  (more_3: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_3) ”
  &&  “ (best_3 <= cols) ”
  &&  “ (more_3 = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_3 = 1) -> (CityEnumerationBest h mask_3 rows cols best_3 )) ”
  &&  “ ((more_3 = 0) -> (CityMinimum h rows cols best_3 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_3)
  **  ((( &( "more" ) )) # Int  |-> more_3)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
.

Definition city_exhaustive_entail_wit_2_2 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (retval: Z) (retval_2: Z) (s: (@list Z)) (q: (@list Z)) (retval_3: Z) (mask_2: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1)))) (PreH2 : (retval_3 = 0)) (PreH3 : ((CityMaskRank (mask)) = ((CityMaskLimit (cols)) - 1 ))) (PreH4 : ((CityMaskRank (mask_2)) = 0)) (PreH5 : (retval_2 = 0)) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= cols)) (PreH8 : (CityFloodResult h mask s rows cols cols retval_2 )) (PreH9 : (retval < best)) (PreH10 : (retval = (sum (mask)))) (PreH11 : (0 <= retval)) (PreH12 : (retval <= cols)) (PreH13 : (more <> 0)) (PreH14 : (1 <= rows)) (PreH15 : (rows <= 500)) (PreH16 : (1 <= cols)) (PreH17 : (cols <= 500)) (PreH18 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH19 : (1 <= best)) (PreH20 : (best <= cols)) (PreH21 : (more = 1)) (PreH22 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH23 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH24 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full selected cols mask_2 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "more" ) )) # Int  |-> retval_3)
|--
  (EX (best_2: Z)  (more_2: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (more_2 = 0) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_2 = 1) -> (CityEnumerationBest h mask_3 rows cols best_2 )) ”
  &&  “ ((more_2 = 0) -> (CityMinimum h rows cols best_2 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
  ||
  (EX (best_3: Z)  (more_3: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_3) ”
  &&  “ (best_3 <= cols) ”
  &&  “ (more_3 = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_3 = 1) -> (CityEnumerationBest h mask_3 rows cols best_3 )) ”
  &&  “ ((more_3 = 0) -> (CityMinimum h rows cols best_3 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_3)
  **  ((( &( "more" ) )) # Int  |-> more_3)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
.

Definition city_exhaustive_entail_wit_2_3 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (retval: Z) (retval_2: Z) (s: (@list Z)) (q: (@list Z)) (retval_3: Z) (mask_2: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1)))) (PreH2 : (retval_3 = 1)) (PreH3 : ((CityMaskRank (mask_2)) = ((CityMaskRank (mask)) + 1 ))) (PreH4 : (retval_2 <> 0)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= cols)) (PreH7 : (CityFloodResult h mask s rows cols cols retval_2 )) (PreH8 : (retval < best)) (PreH9 : (retval = (sum (mask)))) (PreH10 : (0 <= retval)) (PreH11 : (retval <= cols)) (PreH12 : (more <> 0)) (PreH13 : (1 <= rows)) (PreH14 : (rows <= 500)) (PreH15 : (1 <= cols)) (PreH16 : (cols <= 500)) (PreH17 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH18 : (1 <= best)) (PreH19 : (best <= cols)) (PreH20 : (more = 1)) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH22 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH23 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full selected cols mask_2 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> retval_3)
|--
  (EX (best_2: Z)  (more_2: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (more_2 = 0) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_2 = 1) -> (CityEnumerationBest h mask_3 rows cols best_2 )) ”
  &&  “ ((more_2 = 0) -> (CityMinimum h rows cols best_2 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
  ||
  (EX (best_3: Z)  (more_3: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_3) ”
  &&  “ (best_3 <= cols) ”
  &&  “ (more_3 = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_3 = 1) -> (CityEnumerationBest h mask_3 rows cols best_3 )) ”
  &&  “ ((more_3 = 0) -> (CityMinimum h rows cols best_3 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_3)
  **  ((( &( "more" ) )) # Int  |-> more_3)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
.

Definition city_exhaustive_entail_wit_2_4 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (retval: Z) (retval_2: Z) (s: (@list Z)) (q: (@list Z)) (retval_3: Z) (mask_2: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1)))) (PreH2 : (retval_3 = 0)) (PreH3 : ((CityMaskRank (mask)) = ((CityMaskLimit (cols)) - 1 ))) (PreH4 : ((CityMaskRank (mask_2)) = 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 <= cols)) (PreH8 : (CityFloodResult h mask s rows cols cols retval_2 )) (PreH9 : (retval < best)) (PreH10 : (retval = (sum (mask)))) (PreH11 : (0 <= retval)) (PreH12 : (retval <= cols)) (PreH13 : (more <> 0)) (PreH14 : (1 <= rows)) (PreH15 : (rows <= 500)) (PreH16 : (1 <= cols)) (PreH17 : (cols <= 500)) (PreH18 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH19 : (1 <= best)) (PreH20 : (best <= cols)) (PreH21 : (more = 1)) (PreH22 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH23 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH24 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full selected cols mask_2 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> retval_3)
|--
  (EX (best_2: Z)  (more_2: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (more_2 = 0) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_2 = 1) -> (CityEnumerationBest h mask_3 rows cols best_2 )) ”
  &&  “ ((more_2 = 0) -> (CityMinimum h rows cols best_2 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
  ||
  (EX (best_3: Z)  (more_3: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_3) ”
  &&  “ (best_3 <= cols) ”
  &&  “ (more_3 = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_3 = 1) -> (CityEnumerationBest h mask_3 rows cols best_3 )) ”
  &&  “ ((more_3 = 0) -> (CityMinimum h rows cols best_3 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_3)
  **  ((( &( "more" ) )) # Int  |-> more_3)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
.

Definition city_exhaustive_entail_wit_2_5 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z)) (retval: Z) (retval_2: Z) (mask_2: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1)))) (PreH2 : (retval_2 = 1)) (PreH3 : ((CityMaskRank (mask_2)) = ((CityMaskRank (mask)) + 1 ))) (PreH4 : (retval >= best)) (PreH5 : (retval = (sum (mask)))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= cols)) (PreH8 : (more <> 0)) (PreH9 : (1 <= rows)) (PreH10 : (rows <= 500)) (PreH11 : (1 <= cols)) (PreH12 : (cols <= 500)) (PreH13 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH14 : (1 <= best)) (PreH15 : (best <= cols)) (PreH16 : (more = 1)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH18 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH19 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full selected cols mask_2 )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> retval_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  (EX (best_2: Z)  (more_2: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (more_2 = 0) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_2 = 1) -> (CityEnumerationBest h mask_3 rows cols best_2 )) ”
  &&  “ ((more_2 = 0) -> (CityMinimum h rows cols best_2 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
  ||
  (EX (best_3: Z)  (more_3: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_3) ”
  &&  “ (best_3 <= cols) ”
  &&  “ (more_3 = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_3 = 1) -> (CityEnumerationBest h mask_3 rows cols best_3 )) ”
  &&  “ ((more_3 = 0) -> (CityMinimum h rows cols best_3 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_3)
  **  ((( &( "more" ) )) # Int  |-> more_3)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
.

Definition city_exhaustive_entail_wit_2_6 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z)) (retval: Z) (retval_2: Z) (mask_2: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1)))) (PreH2 : (retval_2 = 0)) (PreH3 : ((CityMaskRank (mask)) = ((CityMaskLimit (cols)) - 1 ))) (PreH4 : ((CityMaskRank (mask_2)) = 0)) (PreH5 : (retval >= best)) (PreH6 : (retval = (sum (mask)))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= cols)) (PreH9 : (more <> 0)) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH15 : (1 <= best)) (PreH16 : (best <= cols)) (PreH17 : (more = 1)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH19 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH20 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full selected cols mask_2 )
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "more" ) )) # Int  |-> retval_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  (EX (best_2: Z)  (more_2: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_2) ”
  &&  “ (best_2 <= cols) ”
  &&  “ (more_2 = 0) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_2 = 1) -> (CityEnumerationBest h mask_3 rows cols best_2 )) ”
  &&  “ ((more_2 = 0) -> (CityMinimum h rows cols best_2 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_2)
  **  ((( &( "more" ) )) # Int  |-> more_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
  ||
  (EX (best_3: Z)  (more_3: Z)  (mask_3: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best_3) ”
  &&  “ (best_3 <= cols) ”
  &&  “ (more_3 = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_3) (0)) = 0) \/ (((@Znth Z) (i) (mask_3) (0)) = 1))) ”
  &&  “ ((more_3 = 1) -> (CityEnumerationBest h mask_3 rows cols best_3 )) ”
  &&  “ ((more_3 = 0) -> (CityMinimum h rows cols best_3 )) ”
  &&  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "best" ) )) # Int  |-> best_3)
  **  ((( &( "more" ) )) # Int  |-> more_3)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 ))
.

Definition city_exhaustive_return_wit_1 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z))  (PreH1 : (more = 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH7 : (1 <= best)) (PreH8 : (best <= cols)) (PreH9 : (more = 0)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH11 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH12 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  EX (mask_2: (@list Z))  (s_2: (@list Z))  (q_2: (@list Z)) ,
  “ (1 <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (CityMinimum h rows cols best ) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
.

Definition city_exhaustive_partial_solve_wit_1 :=
forall (h: (@list Z)) (mask0: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : ((CityAllMissing (h) (rows) (cols)) = 0)),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask0 )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
|--
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  (IntArray.full selected cols mask0 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
.

Definition city_exhaustive_partial_solve_wit_2 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z))  (PreH1 : (more <> 0)) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH7 : (1 <= best)) (PreH8 : (best <= cols)) (PreH9 : (more = 1)) (PreH10 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH11 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH12 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (more <> 0) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (more = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ ((more = 1) -> (CityEnumerationBest h mask rows cols best )) ”
  &&  “ ((more = 0) -> (CityMinimum h rows cols best )) ”
  &&  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_exhaustive_partial_solve_wit_3 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (retval < best)) (PreH2 : (retval = (sum (mask)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= cols)) (PreH5 : (more <> 0)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH11 : (1 <= best)) (PreH12 : (best <= cols)) (PreH13 : (more = 1)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH15 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH16 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (retval < best) ”
  &&  “ (retval = (sum (mask))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (more <> 0) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (more = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ ((more = 1) -> (CityEnumerationBest h mask rows cols best )) ”
  &&  “ ((more = 0) -> (CityMinimum h rows cols best )) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_exhaustive_partial_solve_wit_4 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (retval: Z) (retval_2: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (retval_2 = 0)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= cols)) (PreH4 : (CityFloodResult h mask s rows cols cols retval_2 )) (PreH5 : (retval < best)) (PreH6 : (retval = (sum (mask)))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= cols)) (PreH9 : (more <> 0)) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH15 : (1 <= best)) (PreH16 : (best <= cols)) (PreH17 : (more = 1)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH19 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH20 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (retval_2 = 0) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= cols) ”
  &&  “ (CityFloodResult h mask s rows cols cols retval_2 ) ”
  &&  “ (retval < best) ”
  &&  “ (retval = (sum (mask))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (more <> 0) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (more = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ ((more = 1) -> (CityEnumerationBest h mask rows cols best )) ”
  &&  “ ((more = 0) -> (CityMinimum h rows cols best )) ”
  &&  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_exhaustive_partial_solve_wit_5 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (retval: Z) (retval_2: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= cols)) (PreH4 : (CityFloodResult h mask s rows cols cols retval_2 )) (PreH5 : (retval < best)) (PreH6 : (retval = (sum (mask)))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= cols)) (PreH9 : (more <> 0)) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH15 : (1 <= best)) (PreH16 : (best <= cols)) (PreH17 : (more = 1)) (PreH18 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH19 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH20 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= cols) ”
  &&  “ (CityFloodResult h mask s rows cols cols retval_2 ) ”
  &&  “ (retval < best) ”
  &&  “ (retval = (sum (mask))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (more <> 0) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (more = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ ((more = 1) -> (CityEnumerationBest h mask rows cols best )) ”
  &&  “ ((more = 0) -> (CityMinimum h rows cols best )) ”
  &&  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition city_exhaustive_partial_solve_wit_6 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (selected: Z) (seen: Z) (queue: Z) (best: Z) (more: Z) (mask: (@list Z)) (s: (@list Z)) (q: (@list Z)) (retval: Z)  (PreH1 : (retval >= best)) (PreH2 : (retval = (sum (mask)))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= cols)) (PreH5 : (more <> 0)) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : ((CityAllMissing (h) (rows) (cols)) = 0)) (PreH11 : (1 <= best)) (PreH12 : (best <= cols)) (PreH13 : (more = 1)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1)))) (PreH15 : ((more = 1) -> (CityEnumerationBest h mask rows cols best ))) (PreH16 : ((more = 0) -> (CityMinimum h rows cols best ))),
  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ (retval >= best) ”
  &&  “ (retval = (sum (mask))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (more <> 0) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (1 <= best) ”
  &&  “ (best <= cols) ”
  &&  “ (more = 1) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ ((more = 1) -> (CityEnumerationBest h mask rows cols best )) ”
  &&  “ ((more = 0) -> (CityMinimum h rows cols best )) ”
  &&  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

(*----- Function water_to_city -----*)

Definition water_to_city_safety_wit_1 :=
forall (h: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (mask0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (1 <= max_height)) (PreH6 : (max_height <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "cells" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
  **  (IntArray.full selected cols mask0 )
|--
  “ ((rows * cols ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rows * cols )) ”
.

Definition water_to_city_safety_wit_2 :=
forall (h: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (mask0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (1 <= max_height)) (PreH6 : (max_height <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
  **  (IntArray.full selected cols mask0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition water_to_city_safety_wit_3 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (0 <= retval)) (PreH2 : (retval <= cols)) (PreH3 : (CityFloodResult h mask s rows cols cols retval )) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH5 : (1 <= rows)) (PreH6 : (rows <= 500)) (PreH7 : (1 <= cols)) (PreH8 : (cols <= 500)) (PreH9 : (1 <= max_height)) (PreH10 : (max_height <= 1000000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition water_to_city_safety_wit_4 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (retval > 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= cols)) (PreH4 : (CityFloodResult h mask s rows cols cols retval )) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (1 <= max_height)) (PreH11 : (max_height <= 1000000)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  “ (retval <> (INT_MIN)) ”
.

Definition water_to_city_safety_wit_5 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (q: (@list Z))  (PreH1 : (0 <= retval_3)) (PreH2 : (retval_3 <= cols)) (PreH3 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH4 : (1 <= retval_2)) (PreH5 : (retval_2 <= cols)) (PreH6 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH7 : (CityBoundsTable h l r rows cols )) (PreH8 : (retval <= 0)) (PreH9 : (0 <= retval)) (PreH10 : (retval <= cols)) (PreH11 : (CityFloodResult h mask s rows cols cols retval )) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH13 : (1 <= rows)) (PreH14 : (rows <= 500)) (PreH15 : (1 <= cols)) (PreH16 : (cols <= 500)) (PreH17 : (1 <= max_height)) (PreH18 : (max_height <= 1000000)) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  ((( &( "factories" ) )) # Int  |-> retval_2)
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  ((( &( "missing" ) )) # Int  |-> retval_3)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition water_to_city_return_wit_1 :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (retval_4: Z) (mask_3: (@list Z)) (s_3: (@list Z)) (q: (@list Z))  (PreH1 : (1 <= retval_4)) (PreH2 : (retval_4 <= cols)) (PreH3 : (CityMinimum h rows cols retval_4 )) (PreH4 : (retval_3 <> 0)) (PreH5 : (0 <= retval_3)) (PreH6 : (retval_3 <= cols)) (PreH7 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH8 : (1 <= retval_2)) (PreH9 : (retval_2 <= cols)) (PreH10 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH11 : (CityBoundsTable h l r rows cols )) (PreH12 : (retval <= 0)) (PreH13 : (0 <= retval)) (PreH14 : (retval <= cols)) (PreH15 : (CityFloodResult h mask s rows cols cols retval )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH17 : (1 <= rows)) (PreH18 : (rows <= 500)) (PreH19 : (1 <= cols)) (PreH20 : (cols <= 500)) (PreH21 : (1 <= max_height)) (PreH22 : (max_height <= 1000000)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_3 )
  **  (IntArray.full seen (rows * cols ) s_3 )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  EX (s_4: (@list Z))  (q_2: (@list Z))  (l_2: (@list Z))  (r_2: (@list Z))  (b_2: (@list Z))  (p_2: (@list Z))  (mask_4: (@list Z)) ,
  “ (WaterCitySpec h rows cols retval_4 ) ”
  &&  “ (1 <= retval_4) ”
  &&  “ (retval_4 <= cols) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s_4 )
  **  (IntArray.full queue (rows * cols ) q_2 )
  **  (IntArray.full left (rows * cols ) l_2 )
  **  (IntArray.full right (rows * cols ) r_2 )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous (rows * cols ) p_2 )
  **  (IntArray.full selected cols mask_4 )
) \/
(
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (retval_4: Z) (mask_3: (@list Z)) (s_3: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH6 : (((@Zlength Z) (s_3)) = (rows * cols ))) (PreH7 : (((@Zlength Z) (mask_3)) = cols)) (PreH8 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH9 : (1 <= retval_4)) (PreH10 : (retval_4 <= cols)) (PreH11 : (CityMinimum h rows cols retval_4 )) (PreH12 : (retval_3 <> 0)) (PreH13 : (0 <= retval_3)) (PreH14 : (retval_3 <= cols)) (PreH15 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH16 : (1 <= retval_2)) (PreH17 : (retval_2 <= cols)) (PreH18 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH19 : (CityBoundsTable h l r rows cols )) (PreH20 : (retval <= 0)) (PreH21 : (0 <= retval)) (PreH22 : (retval <= cols)) (PreH23 : (CityFloodResult h mask s rows cols cols retval )) (PreH24 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH25 : (1 <= rows)) (PreH26 : (rows <= 500)) (PreH27 : (1 <= cols)) (PreH28 : (cols <= 500)) (PreH29 : (1 <= max_height)) (PreH30 : (max_height <= 1000000)) (PreH31 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  TT && emp 
|--
  “ (WaterCitySpec h rows cols retval_4 ) ”
  &&  emp
).

Definition water_to_city_return_wit_1_split_goal_1 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (retval_4: Z) (mask_3: (@list Z)) (s_3: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH6 : (((@Zlength Z) (s_3)) = (rows * cols ))) (PreH7 : (((@Zlength Z) (mask_3)) = cols)) (PreH8 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH9 : (1 <= retval_4)) (PreH10 : (retval_4 <= cols)) (PreH11 : (CityMinimum h rows cols retval_4 )) (PreH12 : (retval_3 <> 0)) (PreH13 : (0 <= retval_3)) (PreH14 : (retval_3 <= cols)) (PreH15 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH16 : (1 <= retval_2)) (PreH17 : (retval_2 <= cols)) (PreH18 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH19 : (CityBoundsTable h l r rows cols )) (PreH20 : (retval <= 0)) (PreH21 : (0 <= retval)) (PreH22 : (retval <= cols)) (PreH23 : (CityFloodResult h mask s rows cols cols retval )) (PreH24 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH25 : (1 <= rows)) (PreH26 : (rows <= 500)) (PreH27 : (1 <= cols)) (PreH28 : (cols <= 500)) (PreH29 : (1 <= max_height)) (PreH30 : (max_height <= 1000000)) (PreH31 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (WaterCitySpec h rows cols retval_4 )
.

Definition water_to_city_return_wit_2 :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (q: (@list Z))  (PreH1 : (retval_3 = 0)) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 <= cols)) (PreH4 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH5 : (1 <= retval_2)) (PreH6 : (retval_2 <= cols)) (PreH7 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH8 : (CityBoundsTable h l r rows cols )) (PreH9 : (retval <= 0)) (PreH10 : (0 <= retval)) (PreH11 : (retval <= cols)) (PreH12 : (CityFloodResult h mask s rows cols cols retval )) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH14 : (1 <= rows)) (PreH15 : (rows <= 500)) (PreH16 : (1 <= cols)) (PreH17 : (cols <= 500)) (PreH18 : (1 <= max_height)) (PreH19 : (max_height <= 1000000)) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  EX (s_3: (@list Z))  (q_2: (@list Z))  (l_2: (@list Z))  (r_2: (@list Z))  (b_2: (@list Z))  (p_2: (@list Z))  (mask_3: (@list Z)) ,
  “ (WaterCitySpec h rows cols retval_2 ) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= cols) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s_3 )
  **  (IntArray.full queue (rows * cols ) q_2 )
  **  (IntArray.full left (rows * cols ) l_2 )
  **  (IntArray.full right (rows * cols ) r_2 )
  **  (IntArray.full bucket_head (max_height + 1 ) b_2 )
  **  (IntArray.full previous (rows * cols ) p_2 )
  **  (IntArray.full selected cols mask_3 )
) \/
(
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH6 : (((@Zlength Z) (s_2)) = (rows * cols ))) (PreH7 : (((@Zlength Z) (mask_2)) = cols)) (PreH8 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH9 : (retval_3 = 0)) (PreH10 : (0 <= retval_3)) (PreH11 : (retval_3 <= cols)) (PreH12 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH13 : (1 <= retval_2)) (PreH14 : (retval_2 <= cols)) (PreH15 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH16 : (CityBoundsTable h l r rows cols )) (PreH17 : (retval <= 0)) (PreH18 : (0 <= retval)) (PreH19 : (retval <= cols)) (PreH20 : (CityFloodResult h mask s rows cols cols retval )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH22 : (1 <= rows)) (PreH23 : (rows <= 500)) (PreH24 : (1 <= cols)) (PreH25 : (cols <= 500)) (PreH26 : (1 <= max_height)) (PreH27 : (max_height <= 1000000)) (PreH28 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  TT && emp 
|--
  “ (WaterCitySpec h rows cols retval_2 ) ”
  &&  emp
).

Definition water_to_city_return_wit_2_split_goal_1 :=
forall (h: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (p)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (b)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (r)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (l)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH6 : (((@Zlength Z) (s_2)) = (rows * cols ))) (PreH7 : (((@Zlength Z) (mask_2)) = cols)) (PreH8 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH9 : (retval_3 = 0)) (PreH10 : (0 <= retval_3)) (PreH11 : (retval_3 <= cols)) (PreH12 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH13 : (1 <= retval_2)) (PreH14 : (retval_2 <= cols)) (PreH15 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH16 : (CityBoundsTable h l r rows cols )) (PreH17 : (retval <= 0)) (PreH18 : (0 <= retval)) (PreH19 : (retval <= cols)) (PreH20 : (CityFloodResult h mask s rows cols cols retval )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH22 : (1 <= rows)) (PreH23 : (rows <= 500)) (PreH24 : (1 <= cols)) (PreH25 : (cols <= 500)) (PreH26 : (1 <= max_height)) (PreH27 : (max_height <= 1000000)) (PreH28 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (WaterCitySpec h rows cols retval_2 )
.

Definition water_to_city_return_wit_3 :=
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (retval > 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= cols)) (PreH4 : (CityFloodResult h mask s rows cols cols retval )) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (1 <= max_height)) (PreH11 : (max_height <= 1000000)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  EX (s_2: (@list Z))  (q_2: (@list Z))  (l: (@list Z))  (r: (@list Z))  (b: (@list Z))  (p: (@list Z))  (mask_2: (@list Z)) ,
  “ (WaterCitySpec h rows cols (-retval) ) ”
  &&  “ ((-cols) <= (-retval)) ”
  &&  “ ((-retval) < 0) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q_2 )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full selected cols mask_2 )
) \/
(
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (p0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (b0)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH6 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH7 : (((@Zlength Z) (mask)) = cols)) (PreH8 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH9 : (retval > 0)) (PreH10 : (0 <= retval)) (PreH11 : (retval <= cols)) (PreH12 : (CityFloodResult h mask s rows cols cols retval )) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH14 : (1 <= rows)) (PreH15 : (rows <= 500)) (PreH16 : (1 <= cols)) (PreH17 : (cols <= 500)) (PreH18 : (1 <= max_height)) (PreH19 : (max_height <= 1000000)) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  TT && emp 
|--
  “ (WaterCitySpec h rows cols (-retval) ) ”
  &&  emp
).

Definition water_to_city_return_wit_3_split_goal_1 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (rows: Z) (cols: Z) (max_height: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (((@Zlength Z) (p0)) = (rows * cols ))) (PreH2 : (((@Zlength Z) (b0)) = (max_height + 1 ))) (PreH3 : (((@Zlength Z) (r0)) = (rows * cols ))) (PreH4 : (((@Zlength Z) (l0)) = (rows * cols ))) (PreH5 : (((@Zlength Z) (q)) = (rows * cols ))) (PreH6 : (((@Zlength Z) (s)) = (rows * cols ))) (PreH7 : (((@Zlength Z) (mask)) = cols)) (PreH8 : (((@Zlength Z) (h)) = (rows * cols ))) (PreH9 : (retval > 0)) (PreH10 : (0 <= retval)) (PreH11 : (retval <= cols)) (PreH12 : (CityFloodResult h mask s rows cols cols retval )) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH14 : (1 <= rows)) (PreH15 : (rows <= 500)) (PreH16 : (1 <= cols)) (PreH17 : (cols <= 500)) (PreH18 : (1 <= max_height)) (PreH19 : (max_height <= 1000000)) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (WaterCitySpec h rows cols (-retval) )
.

Definition water_to_city_partial_solve_wit_1 :=
forall (h: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (mask0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z)  (PreH1 : (1 <= rows)) (PreH2 : (rows <= 500)) (PreH3 : (1 <= cols)) (PreH4 : (cols <= 500)) (PreH5 : (1 <= max_height)) (PreH6 : (max_height <= 1000000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
  **  (IntArray.full selected cols mask0 )
|--
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full selected cols mask0 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
.

Definition water_to_city_partial_solve_wit_2_pure :=
(
forall (h: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (1 <= max_height)) (PreH7 : (max_height <= 1000000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "missing" ) )) # Int  |->_)
  **  (IntArray.full selected cols mask )
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
) \/
(
forall (h: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z))  (PreH1 : (max_height <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((rows * cols ) <= INT_MAX)) (PreH5 : (max_height >= INT_MIN)) (PreH6 : (cols >= INT_MIN)) (PreH7 : (rows >= INT_MIN)) (PreH8 : ((rows * cols ) >= INT_MIN)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : (1 <= max_height)) (PreH15 : (max_height <= 1000000)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "missing" ) )) # Int  |->_)
  **  (IntArray.full selected cols mask )
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
).

Definition water_to_city_partial_solve_wit_2_pure_split_goal_1 :=
forall (h: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z))  (PreH1 : (max_height <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((rows * cols ) <= INT_MAX)) (PreH5 : (max_height >= INT_MIN)) (PreH6 : (cols >= INT_MIN)) (PreH7 : (rows >= INT_MIN)) (PreH8 : ((rows * cols ) >= INT_MIN)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : (1 <= max_height)) (PreH15 : (max_height <= 1000000)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "missing" ) )) # Int  |->_)
  **  (IntArray.full selected cols mask )
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
.

Definition water_to_city_partial_solve_wit_2_aux :=
forall (h: (@list Z)) (s0: (@list Z)) (q0: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z))  (PreH1 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH2 : (1 <= rows)) (PreH3 : (rows <= 500)) (PreH4 : (1 <= cols)) (PreH5 : (cols <= 500)) (PreH6 : (1 <= max_height)) (PreH7 : (max_height <= 1000000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask) (0)) = 0) \/ (((@Znth Z) (i) (mask) (0)) = 1))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1)) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s0 )
  **  (IntArray.full queue (rows * cols ) q0 )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
.

Definition water_to_city_partial_solve_wit_2 := water_to_city_partial_solve_wit_2_pure -> water_to_city_partial_solve_wit_2_aux.

Definition water_to_city_partial_solve_wit_3 :=
forall (h: (@list Z)) (l0: (@list Z)) (r0: (@list Z)) (b0: (@list Z)) (p0: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z))  (PreH1 : (retval <= 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= cols)) (PreH4 : (CityFloodResult h mask s rows cols cols retval )) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH6 : (1 <= rows)) (PreH7 : (rows <= 500)) (PreH8 : (1 <= cols)) (PreH9 : (cols <= 500)) (PreH10 : (1 <= max_height)) (PreH11 : (max_height <= 1000000)) (PreH12 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  “ (retval <= 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (CityFloodResult h mask s rows cols cols retval ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1)) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l0 )
  **  (IntArray.full right (rows * cols ) r0 )
  **  (IntArray.full bucket_head (max_height + 1 ) b0 )
  **  (IntArray.full previous (rows * cols ) p0 )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition water_to_city_partial_solve_wit_4_pure :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (CityBoundsTable h l r rows cols )) (PreH2 : (retval <= 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= cols)) (PreH5 : (CityFloodResult h mask s rows cols cols retval )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (1 <= max_height)) (PreH12 : (max_height <= 1000000)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "factories" ) )) # Int  |->_)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ (CityIntervalAvailable l r cols ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
) \/
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (max_height <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((rows * cols ) <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (max_height >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (rows >= INT_MIN)) (PreH9 : ((rows * cols ) >= INT_MIN)) (PreH10 : (retval >= INT_MIN)) (PreH11 : (CityBoundsTable h l r rows cols )) (PreH12 : (retval <= 0)) (PreH13 : (0 <= retval)) (PreH14 : (retval <= cols)) (PreH15 : (CityFloodResult h mask s rows cols cols retval )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH17 : (1 <= rows)) (PreH18 : (rows <= 500)) (PreH19 : (1 <= cols)) (PreH20 : (cols <= 500)) (PreH21 : (1 <= max_height)) (PreH22 : (max_height <= 1000000)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "factories" ) )) # Int  |->_)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
).

Definition water_to_city_partial_solve_wit_4_pure_split_goal_1 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (max_height <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((rows * cols ) <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (max_height >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (rows >= INT_MIN)) (PreH9 : ((rows * cols ) >= INT_MIN)) (PreH10 : (retval >= INT_MIN)) (PreH11 : (CityBoundsTable h l r rows cols )) (PreH12 : (retval <= 0)) (PreH13 : (0 <= retval)) (PreH14 : (retval <= cols)) (PreH15 : (CityFloodResult h mask s rows cols cols retval )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH17 : (1 <= rows)) (PreH18 : (rows <= 500)) (PreH19 : (1 <= cols)) (PreH20 : (cols <= 500)) (PreH21 : (1 <= max_height)) (PreH22 : (max_height <= 1000000)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "factories" ) )) # Int  |->_)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
.

Definition water_to_city_partial_solve_wit_4_pure_split_goal_2 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (max_height <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((rows * cols ) <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (max_height >= INT_MIN)) (PreH7 : (cols >= INT_MIN)) (PreH8 : (rows >= INT_MIN)) (PreH9 : ((rows * cols ) >= INT_MIN)) (PreH10 : (retval >= INT_MIN)) (PreH11 : (CityBoundsTable h l r rows cols )) (PreH12 : (retval <= 0)) (PreH13 : (0 <= retval)) (PreH14 : (retval <= cols)) (PreH15 : (CityFloodResult h mask s rows cols cols retval )) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH17 : (1 <= rows)) (PreH18 : (rows <= 500)) (PreH19 : (1 <= cols)) (PreH20 : (cols <= 500)) (PreH21 : (1 <= max_height)) (PreH22 : (max_height <= 1000000)) (PreH23 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  ((( &( "factories" ) )) # Int  |->_)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ (CityIntervalAvailable l r cols ) ”
.

Definition water_to_city_partial_solve_wit_4_aux :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z))  (PreH1 : (CityBoundsTable h l r rows cols )) (PreH2 : (retval <= 0)) (PreH3 : (0 <= retval)) (PreH4 : (retval <= cols)) (PreH5 : (CityFloodResult h mask s rows cols cols retval )) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH7 : (1 <= rows)) (PreH8 : (rows <= 500)) (PreH9 : (1 <= cols)) (PreH10 : (cols <= 500)) (PreH11 : (1 <= max_height)) (PreH12 : (max_height <= 1000000)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (cols <= (rows * cols )) ”
  &&  “ ((rows * cols ) <= 250000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((0 <= ((@Znth Z) (i) (l) (0))) /\ (((@Znth Z) (i) (l) (0)) <= cols)) /\ (0 <= ((@Znth Z) (i) (r) (0)))) /\ (((@Znth Z) (i) (r) (0)) <= cols))) ”
  &&  “ (CityIntervalAvailable l r cols ) ”
  &&  “ (CityBoundsTable h l r rows cols ) ”
  &&  “ (retval <= 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (CityFloodResult h mask s rows cols cols retval ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1)) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full selected cols mask )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
.

Definition water_to_city_partial_solve_wit_4 := water_to_city_partial_solve_wit_4_pure -> water_to_city_partial_solve_wit_4_aux.

Definition water_to_city_partial_solve_wit_5_pure :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z))  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= cols)) (PreH3 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH4 : (CityBoundsTable h l r rows cols )) (PreH5 : (retval <= 0)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= cols)) (PreH8 : (CityFloodResult h mask s rows cols cols retval )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : (1 <= max_height)) (PreH15 : (max_height <= 1000000)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full selected cols mask_2 )
  **  ((( &( "factories" ) )) # Int  |-> retval_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
) \/
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z))  (PreH1 : (max_height <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((rows * cols ) <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (retval_2 <= INT_MAX)) (PreH7 : (max_height >= INT_MIN)) (PreH8 : (cols >= INT_MIN)) (PreH9 : (rows >= INT_MIN)) (PreH10 : ((rows * cols ) >= INT_MIN)) (PreH11 : (retval >= INT_MIN)) (PreH12 : (retval_2 >= INT_MIN)) (PreH13 : (1 <= retval_2)) (PreH14 : (retval_2 <= cols)) (PreH15 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH16 : (CityBoundsTable h l r rows cols )) (PreH17 : (retval <= 0)) (PreH18 : (0 <= retval)) (PreH19 : (retval <= cols)) (PreH20 : (CityFloodResult h mask s rows cols cols retval )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH22 : (1 <= rows)) (PreH23 : (rows <= 500)) (PreH24 : (1 <= cols)) (PreH25 : (cols <= 500)) (PreH26 : (1 <= max_height)) (PreH27 : (max_height <= 1000000)) (PreH28 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full selected cols mask_2 )
  **  ((( &( "factories" ) )) # Int  |-> retval_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
).

Definition water_to_city_partial_solve_wit_5_pure_split_goal_1 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z))  (PreH1 : (max_height <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((rows * cols ) <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (retval_2 <= INT_MAX)) (PreH7 : (max_height >= INT_MIN)) (PreH8 : (cols >= INT_MIN)) (PreH9 : (rows >= INT_MIN)) (PreH10 : ((rows * cols ) >= INT_MIN)) (PreH11 : (retval >= INT_MIN)) (PreH12 : (retval_2 >= INT_MIN)) (PreH13 : (1 <= retval_2)) (PreH14 : (retval_2 <= cols)) (PreH15 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH16 : (CityBoundsTable h l r rows cols )) (PreH17 : (retval <= 0)) (PreH18 : (0 <= retval)) (PreH19 : (retval <= cols)) (PreH20 : (CityFloodResult h mask s rows cols cols retval )) (PreH21 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH22 : (1 <= rows)) (PreH23 : (rows <= 500)) (PreH24 : (1 <= cols)) (PreH25 : (cols <= 500)) (PreH26 : (1 <= max_height)) (PreH27 : (max_height <= 1000000)) (PreH28 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full selected cols mask_2 )
  **  ((( &( "factories" ) )) # Int  |-> retval_2)
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  ((( &( "missing" ) )) # Int  |-> retval)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
.

Definition water_to_city_partial_solve_wit_5_aux :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (q: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z))  (PreH1 : (1 <= retval_2)) (PreH2 : (retval_2 <= cols)) (PreH3 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH4 : (CityBoundsTable h l r rows cols )) (PreH5 : (retval <= 0)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= cols)) (PreH8 : (CityFloodResult h mask s rows cols cols retval )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH10 : (1 <= rows)) (PreH11 : (rows <= 500)) (PreH12 : (1 <= cols)) (PreH13 : (cols <= 500)) (PreH14 : (1 <= max_height)) (PreH15 : (max_height <= 1000000)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> ((((@Znth Z) (i) (mask_2) (0)) = 0) \/ (((@Znth Z) (i) (mask_2) (0)) = 1))) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= cols) ”
  &&  “ (CityIntervalSolution l r mask_2 cols retval_2 ) ”
  &&  “ (CityBoundsTable h l r rows cols ) ”
  &&  “ (retval <= 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (CityFloodResult h mask s rows cols cols retval ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1)) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
.

Definition water_to_city_partial_solve_wit_5 := water_to_city_partial_solve_wit_5_pure -> water_to_city_partial_solve_wit_5_aux.

Definition water_to_city_partial_solve_wit_6_pure :=
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (q: (@list Z))  (PreH1 : (retval_3 <> 0)) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 <= cols)) (PreH4 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH5 : (1 <= retval_2)) (PreH6 : (retval_2 <= cols)) (PreH7 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH8 : (CityBoundsTable h l r rows cols )) (PreH9 : (retval <= 0)) (PreH10 : (0 <= retval)) (PreH11 : (retval <= cols)) (PreH12 : (CityFloodResult h mask s rows cols cols retval )) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH14 : (1 <= rows)) (PreH15 : (rows <= 500)) (PreH16 : (1 <= cols)) (PreH17 : (cols <= 500)) (PreH18 : (1 <= max_height)) (PreH19 : (max_height <= 1000000)) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  ((( &( "factories" ) )) # Int  |-> retval_2)
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  ((( &( "missing" ) )) # Int  |-> retval_3)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
) \/
(
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (q: (@list Z))  (PreH1 : (max_height <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((rows * cols ) <= INT_MAX)) (PreH5 : (retval_3 <= INT_MAX)) (PreH6 : (retval_2 <= INT_MAX)) (PreH7 : (max_height >= INT_MIN)) (PreH8 : (cols >= INT_MIN)) (PreH9 : (rows >= INT_MIN)) (PreH10 : ((rows * cols ) >= INT_MIN)) (PreH11 : (retval_3 >= INT_MIN)) (PreH12 : (retval_2 >= INT_MIN)) (PreH13 : (retval_3 <> 0)) (PreH14 : (0 <= retval_3)) (PreH15 : (retval_3 <= cols)) (PreH16 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH17 : (1 <= retval_2)) (PreH18 : (retval_2 <= cols)) (PreH19 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH20 : (CityBoundsTable h l r rows cols )) (PreH21 : (retval <= 0)) (PreH22 : (0 <= retval)) (PreH23 : (retval <= cols)) (PreH24 : (CityFloodResult h mask s rows cols cols retval )) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH26 : (1 <= rows)) (PreH27 : (rows <= 500)) (PreH28 : (1 <= cols)) (PreH29 : (cols <= 500)) (PreH30 : (1 <= max_height)) (PreH31 : (max_height <= 1000000)) (PreH32 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  ((( &( "factories" ) )) # Int  |-> retval_2)
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  ((( &( "missing" ) )) # Int  |-> retval_3)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
).

Definition water_to_city_partial_solve_wit_6_pure_split_goal_1 :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (q: (@list Z))  (PreH1 : (max_height <= INT_MAX)) (PreH2 : (cols <= INT_MAX)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((rows * cols ) <= INT_MAX)) (PreH5 : (retval_3 <= INT_MAX)) (PreH6 : (retval_2 <= INT_MAX)) (PreH7 : (max_height >= INT_MIN)) (PreH8 : (cols >= INT_MIN)) (PreH9 : (rows >= INT_MIN)) (PreH10 : ((rows * cols ) >= INT_MIN)) (PreH11 : (retval_3 >= INT_MIN)) (PreH12 : (retval_2 >= INT_MIN)) (PreH13 : (retval_3 <> 0)) (PreH14 : (0 <= retval_3)) (PreH15 : (retval_3 <= cols)) (PreH16 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH17 : (1 <= retval_2)) (PreH18 : (retval_2 <= cols)) (PreH19 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH20 : (CityBoundsTable h l r rows cols )) (PreH21 : (retval <= 0)) (PreH22 : (0 <= retval)) (PreH23 : (retval <= cols)) (PreH24 : (CityFloodResult h mask s rows cols cols retval )) (PreH25 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH26 : (1 <= rows)) (PreH27 : (rows <= 500)) (PreH28 : (1 <= cols)) (PreH29 : (cols <= 500)) (PreH30 : (1 <= max_height)) (PreH31 : (max_height <= 1000000)) (PreH32 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  ((( &( "factories" ) )) # Int  |-> retval_2)
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
  **  ((( &( "missing" ) )) # Int  |-> retval_3)
  **  ((( &( "cells" ) )) # Int  |-> (rows * cols ))
  **  ((( &( "height" ) )) # Ptr  |-> height)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "cols" ) )) # Int  |-> cols)
  **  ((( &( "max_height" ) )) # Int  |-> max_height)
  **  ((( &( "seen" ) )) # Ptr  |-> seen)
  **  ((( &( "queue" ) )) # Ptr  |-> queue)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "bucket_head" ) )) # Ptr  |-> bucket_head)
  **  ((( &( "previous" ) )) # Ptr  |-> previous)
  **  ((( &( "selected" ) )) # Ptr  |-> selected)
|--
  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
.

Definition water_to_city_partial_solve_wit_6_aux :=
forall (h: (@list Z)) (height: Z) (rows: Z) (cols: Z) (max_height: Z) (seen: Z) (queue: Z) (left: Z) (right: Z) (bucket_head: Z) (previous: Z) (selected: Z) (mask: (@list Z)) (retval: Z) (s: (@list Z)) (l: (@list Z)) (r: (@list Z)) (b: (@list Z)) (p: (@list Z)) (retval_2: Z) (mask_2: (@list Z)) (retval_3: Z) (s_2: (@list Z)) (q: (@list Z))  (PreH1 : (retval_3 <> 0)) (PreH2 : (0 <= retval_3)) (PreH3 : (retval_3 <= cols)) (PreH4 : (CityFloodResult h mask_2 s_2 rows cols cols retval_3 )) (PreH5 : (1 <= retval_2)) (PreH6 : (retval_2 <= cols)) (PreH7 : (CityIntervalSolution l r mask_2 cols retval_2 )) (PreH8 : (CityBoundsTable h l r rows cols )) (PreH9 : (retval <= 0)) (PreH10 : (0 <= retval)) (PreH11 : (retval <= cols)) (PreH12 : (CityFloodResult h mask s rows cols cols retval )) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1))) (PreH14 : (1 <= rows)) (PreH15 : (rows <= 500)) (PreH16 : (1 <= cols)) (PreH17 : (cols <= 500)) (PreH18 : (1 <= max_height)) (PreH19 : (max_height <= 1000000)) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height)))),
  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
|--
  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ ((CityAllMissing (h) (rows) (cols)) = 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (0 <= retval_3) ”
  &&  “ (retval_3 <= cols) ”
  &&  “ (CityFloodResult h mask_2 s_2 rows cols cols retval_3 ) ”
  &&  “ (1 <= retval_2) ”
  &&  “ (retval_2 <= cols) ”
  &&  “ (CityIntervalSolution l r mask_2 cols retval_2 ) ”
  &&  “ (CityBoundsTable h l r rows cols ) ”
  &&  “ (retval <= 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= cols) ”
  &&  “ (CityFloodResult h mask s rows cols cols retval ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < cols)) -> (((@Znth Z) (i) (mask) (0)) = 1)) ”
  &&  “ (1 <= rows) ”
  &&  “ (rows <= 500) ”
  &&  “ (1 <= cols) ”
  &&  “ (cols <= 500) ”
  &&  “ (1 <= max_height) ”
  &&  “ (max_height <= 1000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (rows * cols ))) -> ((1 <= ((@Znth Z) (i) (h) (0))) /\ (((@Znth Z) (i) (h) (0)) <= max_height))) ”
  &&  (IntArray.full height (rows * cols ) h )
  **  (IntArray.full selected cols mask_2 )
  **  (IntArray.full seen (rows * cols ) s_2 )
  **  (IntArray.full queue (rows * cols ) q )
  **  (IntArray.full left (rows * cols ) l )
  **  (IntArray.full right (rows * cols ) r )
  **  (IntArray.full bucket_head (max_height + 1 ) b )
  **  (IntArray.full previous (rows * cols ) p )
.

Definition water_to_city_partial_solve_wit_6 := water_to_city_partial_solve_wit_6_pure -> water_to_city_partial_solve_wit_6_aux.

Module Type VC_Correct.


Axiom proof_of_city_fill_selection_safety_wit_1 : city_fill_selection_safety_wit_1.
Axiom proof_of_city_fill_selection_safety_wit_2 : city_fill_selection_safety_wit_2.
Axiom proof_of_city_fill_selection_safety_wit_3 : city_fill_selection_safety_wit_3.
Axiom proof_of_city_fill_selection_entail_wit_1 : city_fill_selection_entail_wit_1.
Axiom proof_of_city_fill_selection_entail_wit_2 : city_fill_selection_entail_wit_2.
Axiom proof_of_city_fill_selection_return_wit_1 : city_fill_selection_return_wit_1.
Axiom proof_of_city_fill_selection_partial_solve_wit_1 : city_fill_selection_partial_solve_wit_1.
Axiom proof_of_city_neighbor_safety_wit_1 : city_neighbor_safety_wit_1.
Axiom proof_of_city_neighbor_safety_wit_2 : city_neighbor_safety_wit_2.
Axiom proof_of_city_neighbor_safety_wit_3 : city_neighbor_safety_wit_3.
Axiom proof_of_city_neighbor_safety_wit_4 : city_neighbor_safety_wit_4.
Axiom proof_of_city_neighbor_safety_wit_5 : city_neighbor_safety_wit_5.
Axiom proof_of_city_neighbor_safety_wit_6 : city_neighbor_safety_wit_6.
Axiom proof_of_city_neighbor_safety_wit_7 : city_neighbor_safety_wit_7.
Axiom proof_of_city_neighbor_safety_wit_8 : city_neighbor_safety_wit_8.
Axiom proof_of_city_neighbor_safety_wit_9 : city_neighbor_safety_wit_9.
Axiom proof_of_city_neighbor_safety_wit_10 : city_neighbor_safety_wit_10.
Axiom proof_of_city_neighbor_safety_wit_11 : city_neighbor_safety_wit_11.
Axiom proof_of_city_neighbor_safety_wit_12 : city_neighbor_safety_wit_12.
Axiom proof_of_city_neighbor_safety_wit_13 : city_neighbor_safety_wit_13.
Axiom proof_of_city_neighbor_safety_wit_14 : city_neighbor_safety_wit_14.
Axiom proof_of_city_neighbor_safety_wit_15 : city_neighbor_safety_wit_15.
Axiom proof_of_city_neighbor_safety_wit_16 : city_neighbor_safety_wit_16.
Axiom proof_of_city_neighbor_safety_wit_17 : city_neighbor_safety_wit_17.
Axiom proof_of_city_neighbor_safety_wit_18 : city_neighbor_safety_wit_18.
Axiom proof_of_city_neighbor_safety_wit_19 : city_neighbor_safety_wit_19.
Axiom proof_of_city_neighbor_safety_wit_20 : city_neighbor_safety_wit_20.
Axiom proof_of_city_neighbor_safety_wit_21 : city_neighbor_safety_wit_21.
Axiom proof_of_city_neighbor_safety_wit_22 : city_neighbor_safety_wit_22.
Axiom proof_of_city_neighbor_safety_wit_23 : city_neighbor_safety_wit_23.
Axiom proof_of_city_neighbor_safety_wit_24 : city_neighbor_safety_wit_24.
Axiom proof_of_city_neighbor_return_wit_1 : city_neighbor_return_wit_1.
Axiom proof_of_city_neighbor_return_wit_2 : city_neighbor_return_wit_2.
Axiom proof_of_city_neighbor_return_wit_3 : city_neighbor_return_wit_3.
Axiom proof_of_city_neighbor_return_wit_4 : city_neighbor_return_wit_4.
Axiom proof_of_city_neighbor_return_wit_5 : city_neighbor_return_wit_5.
Axiom proof_of_city_neighbor_return_wit_6 : city_neighbor_return_wit_6.
Axiom proof_of_city_neighbor_return_wit_7 : city_neighbor_return_wit_7.
Axiom proof_of_city_neighbor_return_wit_8 : city_neighbor_return_wit_8.
Axiom proof_of_city_flood_safety_wit_1 : city_flood_safety_wit_1.
Axiom proof_of_city_flood_safety_wit_2 : city_flood_safety_wit_2.
Axiom proof_of_city_flood_safety_wit_3 : city_flood_safety_wit_3.
Axiom proof_of_city_flood_safety_wit_4 : city_flood_safety_wit_4.
Axiom proof_of_city_flood_safety_wit_5 : city_flood_safety_wit_5.
Axiom proof_of_city_flood_safety_wit_6 : city_flood_safety_wit_6.
Axiom proof_of_city_flood_safety_wit_7 : city_flood_safety_wit_7.
Axiom proof_of_city_flood_safety_wit_8 : city_flood_safety_wit_8.
Axiom proof_of_city_flood_safety_wit_9 : city_flood_safety_wit_9.
Axiom proof_of_city_flood_safety_wit_10 : city_flood_safety_wit_10.
Axiom proof_of_city_flood_safety_wit_11 : city_flood_safety_wit_11.
Axiom proof_of_city_flood_safety_wit_12 : city_flood_safety_wit_12.
Axiom proof_of_city_flood_safety_wit_13 : city_flood_safety_wit_13.
Axiom proof_of_city_flood_safety_wit_14 : city_flood_safety_wit_14.
Axiom proof_of_city_flood_safety_wit_15 : city_flood_safety_wit_15.
Axiom proof_of_city_flood_safety_wit_16 : city_flood_safety_wit_16.
Axiom proof_of_city_flood_safety_wit_17 : city_flood_safety_wit_17.
Axiom proof_of_city_flood_safety_wit_18 : city_flood_safety_wit_18.
Axiom proof_of_city_flood_safety_wit_19 : city_flood_safety_wit_19.
Axiom proof_of_city_flood_safety_wit_20 : city_flood_safety_wit_20.
Axiom proof_of_city_flood_safety_wit_21 : city_flood_safety_wit_21.
Axiom proof_of_city_flood_safety_wit_22 : city_flood_safety_wit_22.
Axiom proof_of_city_flood_safety_wit_23 : city_flood_safety_wit_23.
Axiom proof_of_city_flood_safety_wit_24 : city_flood_safety_wit_24.
Axiom proof_of_city_flood_safety_wit_25 : city_flood_safety_wit_25.
Axiom proof_of_city_flood_safety_wit_26 : city_flood_safety_wit_26.
Axiom proof_of_city_flood_safety_wit_27 : city_flood_safety_wit_27.
Axiom proof_of_city_flood_safety_wit_28 : city_flood_safety_wit_28.
Axiom proof_of_city_flood_safety_wit_29 : city_flood_safety_wit_29.
Axiom proof_of_city_flood_safety_wit_30 : city_flood_safety_wit_30.
Axiom proof_of_city_flood_safety_wit_31 : city_flood_safety_wit_31.
Axiom proof_of_city_flood_safety_wit_32 : city_flood_safety_wit_32.
Axiom proof_of_city_flood_safety_wit_33 : city_flood_safety_wit_33.
Axiom proof_of_city_flood_safety_wit_34 : city_flood_safety_wit_34.
Axiom proof_of_city_flood_safety_wit_35 : city_flood_safety_wit_35.
Axiom proof_of_city_flood_safety_wit_36 : city_flood_safety_wit_36.
Axiom proof_of_city_flood_safety_wit_37 : city_flood_safety_wit_37.
Axiom proof_of_city_flood_safety_wit_38 : city_flood_safety_wit_38.
Axiom proof_of_city_flood_safety_wit_39 : city_flood_safety_wit_39.
Axiom proof_of_city_flood_safety_wit_40 : city_flood_safety_wit_40.
Axiom proof_of_city_flood_safety_wit_41 : city_flood_safety_wit_41.
Axiom proof_of_city_flood_safety_wit_42 : city_flood_safety_wit_42.
Axiom proof_of_city_flood_safety_wit_43 : city_flood_safety_wit_43.
Axiom proof_of_city_flood_safety_wit_44 : city_flood_safety_wit_44.
Axiom proof_of_city_flood_entail_wit_1 : city_flood_entail_wit_1.
Axiom proof_of_city_flood_entail_wit_2 : city_flood_entail_wit_2.
Axiom proof_of_city_flood_entail_wit_3 : city_flood_entail_wit_3.
Axiom proof_of_city_flood_entail_wit_4_1 : city_flood_entail_wit_4_1.
Axiom proof_of_city_flood_entail_wit_4_2 : city_flood_entail_wit_4_2.
Axiom proof_of_city_flood_entail_wit_5 : city_flood_entail_wit_5.
Axiom proof_of_city_flood_entail_wit_6 : city_flood_entail_wit_6.
Axiom proof_of_city_flood_entail_wit_7 : city_flood_entail_wit_7.
Axiom proof_of_city_flood_entail_wit_8_1 : city_flood_entail_wit_8_1.
Axiom proof_of_city_flood_entail_wit_8_2 : city_flood_entail_wit_8_2.
Axiom proof_of_city_flood_entail_wit_8_3 : city_flood_entail_wit_8_3.
Axiom proof_of_city_flood_entail_wit_8_4 : city_flood_entail_wit_8_4.
Axiom proof_of_city_flood_entail_wit_9 : city_flood_entail_wit_9.
Axiom proof_of_city_flood_entail_wit_10 : city_flood_entail_wit_10.
Axiom proof_of_city_flood_entail_wit_11_1 : city_flood_entail_wit_11_1.
Axiom proof_of_city_flood_entail_wit_11_2 : city_flood_entail_wit_11_2.
Axiom proof_of_city_flood_return_wit_1 : city_flood_return_wit_1.
Axiom proof_of_city_flood_partial_solve_wit_1 : city_flood_partial_solve_wit_1.
Axiom proof_of_city_flood_partial_solve_wit_2 : city_flood_partial_solve_wit_2.
Axiom proof_of_city_flood_partial_solve_wit_3 : city_flood_partial_solve_wit_3.
Axiom proof_of_city_flood_partial_solve_wit_4 : city_flood_partial_solve_wit_4.
Axiom proof_of_city_flood_partial_solve_wit_5 : city_flood_partial_solve_wit_5.
Axiom proof_of_city_flood_partial_solve_wit_6 : city_flood_partial_solve_wit_6.
Axiom proof_of_city_flood_partial_solve_wit_7 : city_flood_partial_solve_wit_7.
Axiom proof_of_city_flood_partial_solve_wit_8 : city_flood_partial_solve_wit_8.
Axiom proof_of_city_flood_partial_solve_wit_9 : city_flood_partial_solve_wit_9.
Axiom proof_of_city_flood_partial_solve_wit_10 : city_flood_partial_solve_wit_10.
Axiom proof_of_city_flood_partial_solve_wit_11 : city_flood_partial_solve_wit_11.
Axiom proof_of_city_flood_partial_solve_wit_12 : city_flood_partial_solve_wit_12.
Axiom proof_of_city_make_buckets_safety_wit_1 : city_make_buckets_safety_wit_1.
Axiom proof_of_city_make_buckets_safety_wit_2 : city_make_buckets_safety_wit_2.
Axiom proof_of_city_make_buckets_safety_wit_3 : city_make_buckets_safety_wit_3.
Axiom proof_of_city_make_buckets_safety_wit_4 : city_make_buckets_safety_wit_4.
Axiom proof_of_city_make_buckets_safety_wit_5 : city_make_buckets_safety_wit_5.
Axiom proof_of_city_make_buckets_safety_wit_6 : city_make_buckets_safety_wit_6.
Axiom proof_of_city_make_buckets_safety_wit_7 : city_make_buckets_safety_wit_7.
Axiom proof_of_city_make_buckets_safety_wit_8 : city_make_buckets_safety_wit_8.
Axiom proof_of_city_make_buckets_entail_wit_1 : city_make_buckets_entail_wit_1.
Axiom proof_of_city_make_buckets_entail_wit_2 : city_make_buckets_entail_wit_2.
Axiom proof_of_city_make_buckets_entail_wit_3 : city_make_buckets_entail_wit_3.
Axiom proof_of_city_make_buckets_entail_wit_4 : city_make_buckets_entail_wit_4.
Axiom proof_of_city_make_buckets_entail_wit_5 : city_make_buckets_entail_wit_5.
Axiom proof_of_city_make_buckets_return_wit_1 : city_make_buckets_return_wit_1.
Axiom proof_of_city_make_buckets_partial_solve_wit_1 : city_make_buckets_partial_solve_wit_1.
Axiom proof_of_city_make_buckets_partial_solve_wit_2 : city_make_buckets_partial_solve_wit_2.
Axiom proof_of_city_make_buckets_partial_solve_wit_3 : city_make_buckets_partial_solve_wit_3.
Axiom proof_of_city_make_buckets_partial_solve_wit_4 : city_make_buckets_partial_solve_wit_4.
Axiom proof_of_city_make_buckets_partial_solve_wit_5 : city_make_buckets_partial_solve_wit_5.
Axiom proof_of_city_cell_bounds_safety_wit_1 : city_cell_bounds_safety_wit_1.
Axiom proof_of_city_cell_bounds_safety_wit_2 : city_cell_bounds_safety_wit_2.
Axiom proof_of_city_cell_bounds_safety_wit_3 : city_cell_bounds_safety_wit_3.
Axiom proof_of_city_cell_bounds_safety_wit_4 : city_cell_bounds_safety_wit_4.
Axiom proof_of_city_cell_bounds_safety_wit_5 : city_cell_bounds_safety_wit_5.
Axiom proof_of_city_cell_bounds_safety_wit_6 : city_cell_bounds_safety_wit_6.
Axiom proof_of_city_cell_bounds_safety_wit_7 : city_cell_bounds_safety_wit_7.
Axiom proof_of_city_cell_bounds_safety_wit_8 : city_cell_bounds_safety_wit_8.
Axiom proof_of_city_cell_bounds_safety_wit_9 : city_cell_bounds_safety_wit_9.
Axiom proof_of_city_cell_bounds_safety_wit_10 : city_cell_bounds_safety_wit_10.
Axiom proof_of_city_cell_bounds_safety_wit_11 : city_cell_bounds_safety_wit_11.
Axiom proof_of_city_cell_bounds_safety_wit_12 : city_cell_bounds_safety_wit_12.
Axiom proof_of_city_cell_bounds_safety_wit_13 : city_cell_bounds_safety_wit_13.
Axiom proof_of_city_cell_bounds_safety_wit_14 : city_cell_bounds_safety_wit_14.
Axiom proof_of_city_cell_bounds_safety_wit_15 : city_cell_bounds_safety_wit_15.
Axiom proof_of_city_cell_bounds_safety_wit_16 : city_cell_bounds_safety_wit_16.
Axiom proof_of_city_cell_bounds_safety_wit_17 : city_cell_bounds_safety_wit_17.
Axiom proof_of_city_cell_bounds_safety_wit_18 : city_cell_bounds_safety_wit_18.
Axiom proof_of_city_cell_bounds_safety_wit_19 : city_cell_bounds_safety_wit_19.
Axiom proof_of_city_cell_bounds_safety_wit_20 : city_cell_bounds_safety_wit_20.
Axiom proof_of_city_cell_bounds_safety_wit_21 : city_cell_bounds_safety_wit_21.
Axiom proof_of_city_cell_bounds_safety_wit_22 : city_cell_bounds_safety_wit_22.
Axiom proof_of_city_cell_bounds_entail_wit_1_1 : city_cell_bounds_entail_wit_1_1.
Axiom proof_of_city_cell_bounds_entail_wit_1_2 : city_cell_bounds_entail_wit_1_2.
Axiom proof_of_city_cell_bounds_entail_wit_2_1 : city_cell_bounds_entail_wit_2_1.
Axiom proof_of_city_cell_bounds_entail_wit_2_2 : city_cell_bounds_entail_wit_2_2.
Axiom proof_of_city_cell_bounds_entail_wit_2_3 : city_cell_bounds_entail_wit_2_3.
Axiom proof_of_city_cell_bounds_entail_wit_2_4 : city_cell_bounds_entail_wit_2_4.
Axiom proof_of_city_cell_bounds_entail_wit_2_5 : city_cell_bounds_entail_wit_2_5.
Axiom proof_of_city_cell_bounds_entail_wit_2_6 : city_cell_bounds_entail_wit_2_6.
Axiom proof_of_city_cell_bounds_return_wit_1 : city_cell_bounds_return_wit_1.
Axiom proof_of_city_cell_bounds_partial_solve_wit_1 : city_cell_bounds_partial_solve_wit_1.
Axiom proof_of_city_cell_bounds_partial_solve_wit_2 : city_cell_bounds_partial_solve_wit_2.
Axiom proof_of_city_cell_bounds_partial_solve_wit_3 : city_cell_bounds_partial_solve_wit_3.
Axiom proof_of_city_cell_bounds_partial_solve_wit_4 : city_cell_bounds_partial_solve_wit_4.
Axiom proof_of_city_cell_bounds_partial_solve_wit_5 : city_cell_bounds_partial_solve_wit_5.
Axiom proof_of_city_cell_bounds_partial_solve_wit_6 : city_cell_bounds_partial_solve_wit_6.
Axiom proof_of_city_cell_bounds_partial_solve_wit_7 : city_cell_bounds_partial_solve_wit_7.
Axiom proof_of_city_cell_bounds_partial_solve_wit_8 : city_cell_bounds_partial_solve_wit_8.
Axiom proof_of_city_cell_bounds_partial_solve_wit_9 : city_cell_bounds_partial_solve_wit_9.
Axiom proof_of_city_cell_bounds_partial_solve_wit_10 : city_cell_bounds_partial_solve_wit_10.
Axiom proof_of_city_cell_bounds_partial_solve_wit_11 : city_cell_bounds_partial_solve_wit_11.
Axiom proof_of_city_bounds_safety_wit_1 : city_bounds_safety_wit_1.
Axiom proof_of_city_bounds_safety_wit_2 : city_bounds_safety_wit_2.
Axiom proof_of_city_bounds_safety_wit_3 : city_bounds_safety_wit_3.
Axiom proof_of_city_bounds_safety_wit_4 : city_bounds_safety_wit_4.
Axiom proof_of_city_bounds_safety_wit_5 : city_bounds_safety_wit_5.
Axiom proof_of_city_bounds_entail_wit_1 : city_bounds_entail_wit_1.
Axiom proof_of_city_bounds_entail_wit_2 : city_bounds_entail_wit_2.
Axiom proof_of_city_bounds_entail_wit_3 : city_bounds_entail_wit_3.
Axiom proof_of_city_bounds_entail_wit_4 : city_bounds_entail_wit_4.
Axiom proof_of_city_bounds_return_wit_1 : city_bounds_return_wit_1.
Axiom proof_of_city_bounds_partial_solve_wit_1 : city_bounds_partial_solve_wit_1.
Axiom proof_of_city_bounds_partial_solve_wit_2 : city_bounds_partial_solve_wit_2.
Axiom proof_of_city_bounds_partial_solve_wit_3_pure : city_bounds_partial_solve_wit_3_pure.
Axiom proof_of_city_bounds_partial_solve_wit_3 : city_bounds_partial_solve_wit_3.
Axiom proof_of_city_bounds_partial_solve_wit_4 : city_bounds_partial_solve_wit_4.
Axiom proof_of_city_interval_cover_safety_wit_1 : city_interval_cover_safety_wit_1.
Axiom proof_of_city_interval_cover_safety_wit_2 : city_interval_cover_safety_wit_2.
Axiom proof_of_city_interval_cover_safety_wit_3 : city_interval_cover_safety_wit_3.
Axiom proof_of_city_interval_cover_safety_wit_4 : city_interval_cover_safety_wit_4.
Axiom proof_of_city_interval_cover_safety_wit_5 : city_interval_cover_safety_wit_5.
Axiom proof_of_city_interval_cover_safety_wit_6 : city_interval_cover_safety_wit_6.
Axiom proof_of_city_interval_cover_safety_wit_7 : city_interval_cover_safety_wit_7.
Axiom proof_of_city_interval_cover_safety_wit_8 : city_interval_cover_safety_wit_8.
Axiom proof_of_city_interval_cover_safety_wit_9 : city_interval_cover_safety_wit_9.
Axiom proof_of_city_interval_cover_safety_wit_10 : city_interval_cover_safety_wit_10.
Axiom proof_of_city_interval_cover_safety_wit_11 : city_interval_cover_safety_wit_11.
Axiom proof_of_city_interval_cover_safety_wit_12 : city_interval_cover_safety_wit_12.
Axiom proof_of_city_interval_cover_safety_wit_13 : city_interval_cover_safety_wit_13.
Axiom proof_of_city_interval_cover_safety_wit_14 : city_interval_cover_safety_wit_14.
Axiom proof_of_city_interval_cover_entail_wit_1 : city_interval_cover_entail_wit_1.
Axiom proof_of_city_interval_cover_entail_wit_2 : city_interval_cover_entail_wit_2.
Axiom proof_of_city_interval_cover_entail_wit_3_1 : city_interval_cover_entail_wit_3_1.
Axiom proof_of_city_interval_cover_entail_wit_3_2 : city_interval_cover_entail_wit_3_2.
Axiom proof_of_city_interval_cover_entail_wit_3_3 : city_interval_cover_entail_wit_3_3.
Axiom proof_of_city_interval_cover_entail_wit_4 : city_interval_cover_entail_wit_4.
Axiom proof_of_city_interval_cover_return_wit_1 : city_interval_cover_return_wit_1.
Axiom proof_of_city_interval_cover_partial_solve_wit_1 : city_interval_cover_partial_solve_wit_1.
Axiom proof_of_city_interval_cover_partial_solve_wit_2 : city_interval_cover_partial_solve_wit_2.
Axiom proof_of_city_interval_cover_partial_solve_wit_3 : city_interval_cover_partial_solve_wit_3.
Axiom proof_of_city_interval_cover_partial_solve_wit_4 : city_interval_cover_partial_solve_wit_4.
Axiom proof_of_city_interval_cover_partial_solve_wit_5 : city_interval_cover_partial_solve_wit_5.
Axiom proof_of_city_count_selected_safety_wit_1 : city_count_selected_safety_wit_1.
Axiom proof_of_city_count_selected_safety_wit_2 : city_count_selected_safety_wit_2.
Axiom proof_of_city_count_selected_safety_wit_3 : city_count_selected_safety_wit_3.
Axiom proof_of_city_count_selected_safety_wit_4 : city_count_selected_safety_wit_4.
Axiom proof_of_city_count_selected_safety_wit_5 : city_count_selected_safety_wit_5.
Axiom proof_of_city_count_selected_entail_wit_1 : city_count_selected_entail_wit_1.
Axiom proof_of_city_count_selected_entail_wit_2 : city_count_selected_entail_wit_2.
Axiom proof_of_city_count_selected_return_wit_1 : city_count_selected_return_wit_1.
Axiom proof_of_city_count_selected_partial_solve_wit_1 : city_count_selected_partial_solve_wit_1.
Axiom proof_of_city_next_selection_safety_wit_1 : city_next_selection_safety_wit_1.
Axiom proof_of_city_next_selection_safety_wit_2 : city_next_selection_safety_wit_2.
Axiom proof_of_city_next_selection_safety_wit_3 : city_next_selection_safety_wit_3.
Axiom proof_of_city_next_selection_safety_wit_4 : city_next_selection_safety_wit_4.
Axiom proof_of_city_next_selection_safety_wit_5 : city_next_selection_safety_wit_5.
Axiom proof_of_city_next_selection_safety_wit_6 : city_next_selection_safety_wit_6.
Axiom proof_of_city_next_selection_safety_wit_7 : city_next_selection_safety_wit_7.
Axiom proof_of_city_next_selection_safety_wit_8 : city_next_selection_safety_wit_8.
Axiom proof_of_city_next_selection_safety_wit_9 : city_next_selection_safety_wit_9.
Axiom proof_of_city_next_selection_safety_wit_10 : city_next_selection_safety_wit_10.
Axiom proof_of_city_next_selection_entail_wit_1 : city_next_selection_entail_wit_1.
Axiom proof_of_city_next_selection_entail_wit_2 : city_next_selection_entail_wit_2.
Axiom proof_of_city_next_selection_return_wit_1 : city_next_selection_return_wit_1.
Axiom proof_of_city_next_selection_return_wit_2 : city_next_selection_return_wit_2.
Axiom proof_of_city_next_selection_partial_solve_wit_1 : city_next_selection_partial_solve_wit_1.
Axiom proof_of_city_next_selection_partial_solve_wit_2 : city_next_selection_partial_solve_wit_2.
Axiom proof_of_city_next_selection_partial_solve_wit_3 : city_next_selection_partial_solve_wit_3.
Axiom proof_of_city_exhaustive_safety_wit_1 : city_exhaustive_safety_wit_1.
Axiom proof_of_city_exhaustive_safety_wit_2 : city_exhaustive_safety_wit_2.
Axiom proof_of_city_exhaustive_safety_wit_3 : city_exhaustive_safety_wit_3.
Axiom proof_of_city_exhaustive_safety_wit_4 : city_exhaustive_safety_wit_4.
Axiom proof_of_city_exhaustive_safety_wit_5 : city_exhaustive_safety_wit_5.
Axiom proof_of_city_exhaustive_safety_wit_6 : city_exhaustive_safety_wit_6.
Axiom proof_of_city_exhaustive_safety_wit_7 : city_exhaustive_safety_wit_7.
Axiom proof_of_city_exhaustive_entail_wit_1 : city_exhaustive_entail_wit_1.
Axiom proof_of_city_exhaustive_entail_wit_2_1 : city_exhaustive_entail_wit_2_1.
Axiom proof_of_city_exhaustive_entail_wit_2_2 : city_exhaustive_entail_wit_2_2.
Axiom proof_of_city_exhaustive_entail_wit_2_3 : city_exhaustive_entail_wit_2_3.
Axiom proof_of_city_exhaustive_entail_wit_2_4 : city_exhaustive_entail_wit_2_4.
Axiom proof_of_city_exhaustive_entail_wit_2_5 : city_exhaustive_entail_wit_2_5.
Axiom proof_of_city_exhaustive_entail_wit_2_6 : city_exhaustive_entail_wit_2_6.
Axiom proof_of_city_exhaustive_return_wit_1 : city_exhaustive_return_wit_1.
Axiom proof_of_city_exhaustive_partial_solve_wit_1 : city_exhaustive_partial_solve_wit_1.
Axiom proof_of_city_exhaustive_partial_solve_wit_2 : city_exhaustive_partial_solve_wit_2.
Axiom proof_of_city_exhaustive_partial_solve_wit_3 : city_exhaustive_partial_solve_wit_3.
Axiom proof_of_city_exhaustive_partial_solve_wit_4 : city_exhaustive_partial_solve_wit_4.
Axiom proof_of_city_exhaustive_partial_solve_wit_5 : city_exhaustive_partial_solve_wit_5.
Axiom proof_of_city_exhaustive_partial_solve_wit_6 : city_exhaustive_partial_solve_wit_6.
Axiom proof_of_water_to_city_safety_wit_1 : water_to_city_safety_wit_1.
Axiom proof_of_water_to_city_safety_wit_2 : water_to_city_safety_wit_2.
Axiom proof_of_water_to_city_safety_wit_3 : water_to_city_safety_wit_3.
Axiom proof_of_water_to_city_safety_wit_4 : water_to_city_safety_wit_4.
Axiom proof_of_water_to_city_safety_wit_5 : water_to_city_safety_wit_5.
Axiom proof_of_water_to_city_return_wit_1 : water_to_city_return_wit_1.
Axiom proof_of_water_to_city_return_wit_2 : water_to_city_return_wit_2.
Axiom proof_of_water_to_city_return_wit_3 : water_to_city_return_wit_3.
Axiom proof_of_water_to_city_partial_solve_wit_1 : water_to_city_partial_solve_wit_1.
Axiom proof_of_water_to_city_partial_solve_wit_2_pure : water_to_city_partial_solve_wit_2_pure.
Axiom proof_of_water_to_city_partial_solve_wit_2 : water_to_city_partial_solve_wit_2.
Axiom proof_of_water_to_city_partial_solve_wit_3 : water_to_city_partial_solve_wit_3.
Axiom proof_of_water_to_city_partial_solve_wit_4_pure : water_to_city_partial_solve_wit_4_pure.
Axiom proof_of_water_to_city_partial_solve_wit_4 : water_to_city_partial_solve_wit_4.
Axiom proof_of_water_to_city_partial_solve_wit_5_pure : water_to_city_partial_solve_wit_5_pure.
Axiom proof_of_water_to_city_partial_solve_wit_5 : water_to_city_partial_solve_wit_5.
Axiom proof_of_water_to_city_partial_solve_wit_6_pure : water_to_city_partial_solve_wit_6_pure.
Axiom proof_of_water_to_city_partial_solve_wit_6 : water_to_city_partial_solve_wit_6.

End VC_Correct.
